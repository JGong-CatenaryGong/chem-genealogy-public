import Proofs

/-!
# 陈述层：卡片陈述的 Lean 定理 / Statement layer: the card statements as Lean theorems

【中文】本模块给出面向关系分析的公开接口。`raci_mechanism` 是主定理，逐字对应卡片陈述：溶液相与聚集相
共享正的辐射速率 $k_r$、非辐射前因子 $A_{nr}$、温度 $T$ 与 Boltzmann 常数 $k_B$；若聚集相的可达势垒严格更大
（$B_{\mathrm{sol}}<B_{\mathrm{agg}}$），则其 $k_{nr}$ 严格更小、$\Phi$ 严格更大。同一模块还给出：

1. `yield_gt_iff_barrier_gt`：量子产额比较与势垒比较的双向判据；
2. `raci_mechanism_of_constants`：把 $k_B$ 取为 kernel `ChemLean.Kernel.PhysicalConstants` 的字段；
3. `raci_mechanism_of_shared` / `raci_mechanism_ofRaw`：在共享参数组 `RACI.SharedParams` 上的实例化
   （结构字段由 `SharedParams.ofRaw_fields` 解包，不隐藏前提）；
4. `raci_mechanism_unit_witness`：具体见证（假设类非空）；
5. `nonradiativeRate_eq_prefactor_mul_boltzmannWeight`：与 kernel `DiscreteEnsemble.boltzmannWeight`
   的数学恒等式（不引入物理桥前提）。

[English] This module is the public interface for relation analysis. `raci_mechanism` is the primary theorem
and mirrors the card statement verbatim: the solution state and the aggregate state share the positive radiative
rate $k_r$, the nonradiative prefactor $A_{nr}$, the temperature $T$ and the Boltzmann constant $k_B$; if the
aggregate has a strictly larger access barrier ($B_{\mathrm{sol}}<B_{\mathrm{agg}}$), then its $k_{nr}$ is
strictly smaller and its $\Phi$ strictly larger. The module also provides:

1. `yield_gt_iff_barrier_gt`: the bidirectional criterion between the yield comparison and the barrier
   comparison;
2. `raci_mechanism_of_constants`: $k_B$ taken from the kernel `ChemLean.Kernel.PhysicalConstants`;
3. `raci_mechanism_of_shared` / `raci_mechanism_ofRaw`: instantiation on the shared parameter group
   `RACI.SharedParams` (its fields are unpacked by `SharedParams.ofRaw_fields`, so no premise is hidden);
4. `raci_mechanism_unit_witness`: a concrete witness (the hypothesis class is nonempty);
5. `nonradiativeRate_eq_prefactor_mul_boltzmannWeight`: a mathematical identity with the kernel
   `DiscreteEnsemble.boltzmannWeight` (no physical bridge premise is introduced).
-/

namespace RACI

open ChemLean.Kernel

/--
【中文】**主定理（锥形交叉受限可达机制）。** 设溶液相与聚集相共享正辐射速率 $k_r$、非辐射前因子
$A_{nr}$、温度 $T$ 与 Boltzmann 常数 $k_B$，非辐射速率 $k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$，
量子产额 $\Phi=k_r/(k_r+k_{nr})$。若聚集相的可达势垒严格更大（$B_{\mathrm{sol}}<B_{\mathrm{agg}}$），
则聚集相的 $k_{nr}$ 严格更小、$\Phi$ 严格更大。结论以受限可达机制与所列参数固定为前提；势垒升高本身是
输入假设，本工件不声称聚集必然提高势垒。

[English] **Primary theorem (restricted access to conical intersection mechanism).** Let the solution state and
the aggregate state share the positive radiative rate $k_r$, the nonradiative prefactor $A_{nr}$, the
temperature $T$ and the Boltzmann constant $k_B$, with nonradiative rate
$k_{nr}=A_{nr}\exp(-B_{\mathrm{access}}/(k_BT))$ and quantum yield $\Phi=k_r/(k_r+k_{nr})$. If the aggregate
has a strictly larger access barrier ($B_{\mathrm{sol}}<B_{\mathrm{agg}}$), then its $k_{nr}$ is strictly
smaller and its $\Phi$ strictly larger. The conclusion is conditional on the restricted-access mechanism and on
holding the listed parameters fixed; the barrier increase itself is an input hypothesis, and this artifact does
not claim that aggregation necessarily raises the barrier.
-/
theorem raci_mechanism (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : Bsol < Bagg) :
    nonradiativeRate Anr Bagg kB T < nonradiativeRate Anr Bsol kB T ∧
    quantumYield kr (nonradiativeRate Anr Bsol kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg kB T) :=
  ⟨nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB,
   quantumYield_lt_of_knr_lt hkr (nonradiativeRate_pos hAnr)
     (nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB)⟩

/--
【中文】双向判据：在共享参数固定且 $k_r>0$、$A_{nr}>0$、$k_B>0$、$T>0$ 下，
$\Phi_{\mathrm{sol}}<\Phi_{\mathrm{agg}}$ 当且仅当 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$。因此“聚集相量子产额
更高”与“聚集相可达势垒更高”在该模型内是同一件事，不存在额外的隐藏前提。

[English] Bidirectional criterion: with the shared parameters fixed and $k_r>0$, $A_{nr}>0$, $k_B>0$, $T>0$,
one has $\Phi_{\mathrm{sol}}<\Phi_{\mathrm{agg}}$ if and only if
$B_{\mathrm{sol}}<B_{\mathrm{agg}}$. Hence "the aggregate has the higher quantum yield" and "the aggregate has
the higher access barrier" are the same statement inside this model, with no extra hidden premise.
-/
theorem yield_gt_iff_barrier_gt (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) :
    quantumYield kr (nonradiativeRate Anr Bsol kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg kB T) ↔ Bsol < Bagg := by
  rw [quantumYield_lt_iff hkr (nonradiativeRate_pos hAnr) (nonradiativeRate_pos hAnr)]
  exact nonradiativeRate_lt_iff hAnr hkB hT

/--
【中文】kernel 常数实例化：把 Boltzmann 常数取为 kernel `ChemLean.Kernel.PhysicalConstants` 的字段
`kB`（其正性由字段 `kB_pos` 给出），其余假设与主定理相同。

[English] Kernel constants instantiation: the Boltzmann constant is taken to be the field `kB` of the kernel
`ChemLean.Kernel.PhysicalConstants` (its positivity is supplied by the field `kB_pos`); all other hypotheses
are those of the primary theorem.
-/
theorem raci_mechanism_of_constants (C : PhysicalConstants) (kr Anr T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) (hB : Bsol < Bagg) :
    nonradiativeRate Anr Bagg C.kB T < nonradiativeRate Anr Bsol C.kB T ∧
    quantumYield kr (nonradiativeRate Anr Bsol C.kB T) <
      quantumYield kr (nonradiativeRate Anr Bagg C.kB T) :=
  raci_mechanism kr Anr C.kB T Bsol Bagg hkr hAnr C.kB_pos hT hB

/--
【中文】共享参数组实例化：对任意 `M : RACI.SharedParams`（溶液相与聚集相共享 $k_r$、$A_{nr}$、$T$、$k_B$），
若 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$，则 `M.rate Bagg < M.rate Bsol` 且
`M.yieldAt Bsol < M.yieldAt Bagg`。

[English] Shared parameter group instantiation: for any `M : RACI.SharedParams` (the solution and aggregate
states share $k_r$, $A_{nr}$, $T$ and $k_B$), if $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ then
`M.rate Bagg < M.rate Bsol` and `M.yieldAt Bsol < M.yieldAt Bagg`.
-/
theorem raci_mechanism_of_shared (M : SharedParams) {Bsol Bagg : ℝ} (hB : Bsol < Bagg) :
    M.rate Bagg < M.rate Bsol ∧ M.yieldAt Bsol < M.yieldAt Bagg :=
  raci_mechanism M.kr M.Anr M.kB M.T Bsol Bagg M.kr_pos M.Anr_pos M.kB_pos M.T_pos hB

/--
【中文】解包形式的实例化：由显式假设 $k_r>0$、$A_{nr}>0$、$T>0$ 与 kernel 常数 `C` 构造参数组，
得到与主定理相同的两条结论。结合 `SharedParams.ofRaw_fields`，结构字段不隐藏任何前提。

[English] Unpacked instantiation: from the explicit hypotheses $k_r>0$, $A_{nr}>0$, $T>0$ and the kernel
constants `C`, build the parameter group and obtain the same two conclusions as the primary theorem. Together
with `SharedParams.ofRaw_fields`, the structure fields hide no premise.
-/
theorem raci_mechanism_ofRaw (C : PhysicalConstants) (kr Anr T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hT : 0 < T) (hB : Bsol < Bagg) :
    (SharedParams.ofRaw C kr Anr T hkr hAnr hT).rate Bagg <
      (SharedParams.ofRaw C kr Anr T hkr hAnr hT).rate Bsol ∧
    (SharedParams.ofRaw C kr Anr T hkr hAnr hT).yieldAt Bsol <
      (SharedParams.ofRaw C kr Anr T hkr hAnr hT).yieldAt Bagg :=
  raci_mechanism_of_shared (SharedParams.ofRaw C kr Anr T hkr hAnr hT) hB

/--
【中文】单位归一化的共享参数组（$k_r=A_{nr}=T=1$，$k_B$ 取自 `RACI.unitConstants`）。仅用于非空见证。

[English] A unit-normalized shared parameter group ($k_r=A_{nr}=T=1$, $k_B$ from `RACI.unitConstants`). Used
only for the non-vacuity witness.
-/
def unitShared : SharedParams := SharedParams.ofRaw unitConstants 1 1 1 one_pos one_pos one_pos

/--
【中文】非空见证：主定理在具体参数组 `RACI.unitShared` 上实例化，势垒取 $B_{\mathrm{sol}}=0$、
$B_{\mathrm{agg}}=1$。因此主定理的假设类非空，结论不是空洞真命题。

[English] Non-vacuity witness: the primary theorem instantiates on the concrete parameter group
`RACI.unitShared` with barriers $B_{\mathrm{sol}}=0$ and $B_{\mathrm{agg}}=1$. Hence the hypothesis class of
the primary theorem is nonempty and the conclusion is not vacuously true.
-/
theorem raci_mechanism_unit_witness :
    unitShared.rate 1 < unitShared.rate 0 ∧ unitShared.yieldAt 0 < unitShared.yieldAt 1 :=
  raci_mechanism_of_shared unitShared zero_lt_one

/--
【中文】与 kernel 统计力学接口的数学恒等式：卡片的非辐射速率等于前因子 $A_{nr}$ 乘以单能级 kernel 系综
`RACI.accessEnsemble`（能级 $B_{\mathrm{access}}$、简并度 1、$\beta=1/(k_BT)$）的
`DiscreteEnsemble.boltzmannWeight`。该式只说明指数因子与 kernel 的 Boltzmann 权重形式相同，
不声称可达势垒是某个正则系综的微观能级，也不引入任何物理桥前提。

[English] Mathematical identity with the kernel statistical-mechanics interface: the card's nonradiative rate
equals the prefactor $A_{nr}$ times the `DiscreteEnsemble.boltzmannWeight` of the single-level kernel ensemble
`RACI.accessEnsemble` (level $B_{\mathrm{access}}$, degeneracy 1, $\beta=1/(k_BT)$). The identity only says
that the exponential factor has the same form as the kernel Boltzmann weight; it does not claim that the access
barrier is a microstate energy of some canonical ensemble, and it introduces no physical bridge premise.
-/
theorem nonradiativeRate_eq_prefactor_mul_boltzmannWeight (Anr B : ℝ) (C : PhysicalConstants) (T : ℝ)
    (hT : 0 < T) :
    nonradiativeRate Anr B C.kB T = Anr * (accessEnsemble C T B hT).boltzmannWeight () := by
  have hbeta : (1 / (C.kB * T)) * B = B / (C.kB * T) := one_div_mul_eq_div (C.kB * T) B
  have hdeg : (accessEnsemble C T B hT).degeneracy () = 1 := rfl
  have hbet : (accessEnsemble C T B hT).beta = 1 / (C.kB * T) := rfl
  have hen : (accessEnsemble C T B hT).energy () = B := rfl
  unfold nonradiativeRate ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight
  rw [hdeg, hbet, hen, hbeta, one_mul]

end RACI
