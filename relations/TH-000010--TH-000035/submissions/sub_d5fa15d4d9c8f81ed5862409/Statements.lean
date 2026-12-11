/-
  Relation artifact — TH-000010 (RACI) × TH-000035 (QuantumYield).

  Statements module: the main declaration `ChemRelation.Result`, the compatibility-boundary and
  exclusion lemmas, and concrete non-vacuity witnesses.

  关系工件 —— TH-000010（锥形交叉受限可达机制）× TH-000035（量子产率）。
  陈述模块：主声明 `ChemRelation.Result`、相容性边界与排除点引理，以及非空具体见证。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

open scoped BigOperators

/-! ## Primary declaration / 主声明 -/

/--
【中文】**主声明（结果等价 + 条件组合）。** 设左侧参数满足主定理 `RACI.raci_mechanism` 的全部
显式假设（$k_r>0$、$A_{nr}>0$、$k_B>0$、$T>0$、$B_{\mathrm{sol}}<B_{\mathrm{agg}}$），并设
`Nsol`、`Nagg` 是同一通道指标类型 `ι` 上的两个右侧并联一阶网络，分别满足显式桥前提
`hBsol`、`hBagg`（指定通道 `i₀` 为辐射通道，其余通道速率之和等于左侧的非辐射速率）。则：

1. （结果等价）左侧量子产额 `RACI.quantumYield kr knr` 恰好等于右侧辐射通道产率
   `QuantumYield.quantumYield N i₀`，两个物态都成立；
2. （右侧 ⇒ 左侧）右侧主定理 `QuantumYield.sum_quantumYield_eq_one` 的守恒恒等式给出左侧的
   双通道分解恒等式 $\Phi+k_{nr}/(k_r+k_{nr})=1$，两个物态都成立；
3. （左侧 ⇒ 右侧）左侧主定理 `RACI.raci_mechanism` 经桥前提运输成右侧词汇：聚集相网络的辐射
   通道产率严格更大，其余通道产率之和严格更小；
4. （条件组合）辐射通道产率的严格比较与其余通道产率之和的反向严格比较等价，这是右侧守恒
   恒等式与左侧单调性合成的结论。

[English] **Main declaration (result equivalence + conditional composition).** Let the left
parameters satisfy all explicit hypotheses of the main theorem `RACI.raci_mechanism` ($k_r>0$,
$A_{nr}>0$, $k_B>0$, $T>0$, $B_{\mathrm{sol}}<B_{\mathrm{agg}}$), and let `Nsol` and `Nagg` be
two right-hand parallel first-order networks over the same channel index type `ι` satisfying the
explicit bridge premises `hBsol` and `hBagg` (the distinguished channel `i₀` is the radiative
channel and the sum of the remaining channel rates equals the left nonradiative rate). Then:

1. (result equivalence) the left quantum yield `RACI.quantumYield kr knr` is exactly the right
   radiative channel yield `QuantumYield.quantumYield N i₀`, for both states;
2. (right ⇒ left) the conservation identity of the right main theorem
   `QuantumYield.sum_quantumYield_eq_one` yields the left two-channel decomposition identity
   $\Phi+k_{nr}/(k_r+k_{nr})=1$, for both states;
3. (left ⇒ right) the left main theorem `RACI.raci_mechanism` is transported through the bridge
   premise into the right vocabulary: the aggregate network has a strictly larger radiative
   channel yield and a strictly smaller sum of remaining channel yields;
4. (conditional composition) the strict comparison of the radiative channel yield is equivalent to
   the reversed strict comparison of the sum of the remaining channel yields, a consequence of
   the right conservation identity combined with the left monotonicity.
-/
theorem Result {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kr Anr kB T Bsol Bagg : ℝ)
    (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : Bsol < Bagg)
    (i₀ : ι)
    (Nsol Nagg : QuantumYield.ParallelDecayNetwork ι)
    (hBsol : bridgePremise Nsol i₀ kr Anr Bsol kB T)
    (hBagg : bridgePremise Nagg i₀ kr Anr Bagg kB T) :
    (RACI.quantumYield kr (RACI.nonradiativeRate Anr Bsol kB T) = QuantumYield.quantumYield Nsol i₀ ∧
     RACI.quantumYield kr (RACI.nonradiativeRate Anr Bagg kB T) = QuantumYield.quantumYield Nagg i₀) ∧
    (RACI.quantumYield kr (RACI.nonradiativeRate Anr Bsol kB T) +
        RACI.nonradiativeRate Anr Bsol kB T / (kr + RACI.nonradiativeRate Anr Bsol kB T) = 1 ∧
     RACI.quantumYield kr (RACI.nonradiativeRate Anr Bagg kB T) +
        RACI.nonradiativeRate Anr Bagg kB T / (kr + RACI.nonradiativeRate Anr Bagg kB T) = 1) ∧
    (QuantumYield.quantumYield Nsol i₀ < QuantumYield.quantumYield Nagg i₀ ∧
     (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield Nagg j) <
       (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield Nsol j)) ∧
    ((QuantumYield.quantumYield Nsol i₀ < QuantumYield.quantumYield Nagg i₀) ↔
     ((∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield Nagg j) <
       (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield Nsol j))) :=
  ⟨⟨quantumYield_eq_of_bridge Nsol i₀ kr Anr Bsol kB T hBsol,
    quantumYield_eq_of_bridge Nagg i₀ kr Anr Bagg kB T hBagg⟩,
   ⟨left_decomposition_of_conservation Nsol i₀ kr Anr Bsol kB T hBsol,
    left_decomposition_of_conservation Nagg i₀ kr Anr Bagg kB T hBagg⟩,
   ⟨yield_strict_of_barrier kr Anr kB T Bsol Bagg hkr hAnr hkB hT hB i₀ Nsol Nagg hBsol hBagg,
    rest_strict_of_barrier kr Anr kB T Bsol Bagg hkr hAnr hkB hT hB i₀ Nsol Nagg hBsol hBagg⟩,
   yield_lt_iff_rest_lt Nsol Nagg i₀⟩

/-! ## Premise dependency / 前提依赖 -/

/--
【中文】**相容性引理（左侧分解恒等式在右侧假设下成立）。** 左侧自身的引理
`RACI.quantumYield_add_nonradiativeFraction` 只需要 $k_r+k_{nr}\neq 0$；右侧的非负性假设
（$k_r>0$、$k_{nr}\ge 0$）已经足够，因此右侧的前提比左侧主定理所需的严格正性更弱。

[English] **Compatibility lemma (the left decomposition identity under right-hand hypotheses).**
The left lemma `RACI.quantumYield_add_nonradiativeFraction` only needs $k_r+k_{nr}\neq 0$; the
right-hand nonnegativity hypotheses ($k_r>0$, $k_{nr}\ge 0$) already suffice, so the right-hand
premises are weaker than the strict positivity required by the left main theorem.
-/
theorem left_decomposition_under_right_hypotheses (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    RACI.quantumYield kr knr + knr / (kr + knr) = 1 :=
  RACI.quantumYield_add_nonradiativeFraction (by linarith)

/--
【中文】**右侧判据的直接实例。** 右侧 `QuantumYield.quantumYield_pos_iff`（通道开放 ⇔ 速率为正）
作用在由左侧参数构造的双通道网络的非辐射通道（通道 `1`）上。

[English] **Direct instance of the right criterion.** The right
`QuantumYield.quantumYield_pos_iff` (channel open ⇔ rate positive) applied to the nonradiative
channel (channel `1`) of the two-channel network built from the left parameters.
-/
theorem nonradiativeChannel_open_iff (kr Anr B kB T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) :
    0 < QuantumYield.quantumYield (twoChannelNetworkOf kr Anr B kB T hkr hAnr) 1 ↔
      0 < RACI.nonradiativeRate Anr B kB T :=
  QuantumYield.quantumYield_pos_iff (twoChannelNetworkOf kr Anr B kB T hkr hAnr) 1

/--
【中文】**前提依赖。** 右侧的“通道开放 ⇔ 速率为正”判据 `QuantumYield.quantumYield_pos_iff`
在桥前提下把左侧的前提缺口 A6（$A_{nr}>0$）识别为非辐射通道开放的条件：其余通道产率之和严格
为正当且仅当 $A_{nr}>0$（只假设 $A_{nr}\ge 0$）。

[English] **Premise dependency.** The right criterion “channel open ⇔ rate positive”
`QuantumYield.quantumYield_pos_iff` identifies, under the bridge premise, the left premise gap A6
($A_{nr}>0$) as the condition for the nonradiative channel to be open: the sum of the remaining
channel yields is strictly positive if and only if $A_{nr}>0$ (only $A_{nr}\ge 0$ is assumed).
-/
theorem rest_open_iff_Anr_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) (kr Anr B kB T : ℝ)
    (hkr : 0 < kr) (hAnr0 : 0 ≤ Anr)
    (h : bridgePremise N i₀ kr Anr B kB T) :
    0 < (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N j) ↔ 0 < Anr := by
  rw [rest_quantumYield_eq N i₀ kr Anr B kB T h]
  have hknr : 0 ≤ RACI.nonradiativeRate Anr B kB T := by
    unfold RACI.nonradiativeRate
    exact mul_nonneg hAnr0 (le_of_lt (Real.exp_pos _))
  have hden : 0 < kr + RACI.nonradiativeRate Anr B kB T := by linarith
  rw [div_pos_iff_of_pos_right hden]
  unfold RACI.nonradiativeRate
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

/-! ## Compatibility boundary: the closed nonradiative channel / 相容性边界：非辐射通道关闭 -/

/--
【中文】**相容性边界（闭通道）。** 若 $A_{nr}=0$（左侧前提缺口 A6 失效），桥前提迫使右侧其余
通道速率之和为 0，于是辐射通道产率恰为 1、其余通道产率之和恰为 0：右侧的守恒恒等式与界仍然
成立，但左侧的严格比较失去前提。

[English] **Compatibility boundary (closed channel).** If $A_{nr}=0$ (the left premise gap A6
fails), the bridge premise forces the sum of the remaining right-hand channel rates to be 0, so
the radiative channel yield is exactly 1 and the sum of the remaining channel yields is exactly
0: the right conservation identity and bounds still hold, while the strict comparison of the left
loses its premise.
-/
theorem closed_channel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) (kr B kB T : ℝ) (hkr : 0 < kr)
    (h : bridgePremise N i₀ kr 0 B kB T) :
    QuantumYield.quantumYield N i₀ = 1 ∧
      (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N j) = 0 := by
  have h0 : RACI.nonradiativeRate 0 B kB T = 0 := by
    unfold RACI.nonradiativeRate
    simp
  constructor
  · rw [← quantumYield_eq_of_bridge N i₀ kr 0 B kB T h, h0]
    unfold RACI.quantumYield
    rw [add_zero, div_self (ne_of_gt hkr)]
  · rw [rest_quantumYield_eq N i₀ kr 0 B kB T h, h0]
    simp

/--
【中文】**相容性边界定理。** 在 $A_{nr}=0$ 的闭通道情形下，两个物态的右侧网络仍各自满足守恒恒等式
$\sum_i\Phi_i=1$，但辐射通道产率相等（都等于 1），左侧主定理的严格上升结论不成立：这是关系
成立的假设边界（左侧前提缺口 A6 不可删除）。假设 `_hB` 记录左侧的势垒前提
$B_{\mathrm{sol}}<B_{\mathrm{agg}}$ 在该边界上仍然成立，但结论不成立。

[English] **Compatibility-boundary theorem.** In the closed-channel case $A_{nr}=0$ the two
right-hand networks still satisfy the conservation identity $\sum_i\Phi_i=1$, but their radiative
channel yields are equal (both equal to 1), so the strict increase of the left main theorem fails:
this is the assumption boundary of the relation (the left premise gap A6 cannot be dropped). The
hypothesis `_hB` records that the left barrier premise $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ still
holds on this boundary while the conclusion does not.
-/
theorem closed_channel_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kr Bsol Bagg kB T : ℝ) (hkr : 0 < kr) (_hB : Bsol < Bagg)
    (i₀ : ι) (Nsol Nagg : QuantumYield.ParallelDecayNetwork ι)
    (hBsol : bridgePremise Nsol i₀ kr 0 Bsol kB T)
    (hBagg : bridgePremise Nagg i₀ kr 0 Bagg kB T) :
    QuantumYield.quantumYield Nsol i₀ = QuantumYield.quantumYield Nagg i₀ ∧
    ¬ (QuantumYield.quantumYield Nsol i₀ < QuantumYield.quantumYield Nagg i₀) ∧
    (∑ i : ι, QuantumYield.quantumYield Nsol i) = 1 ∧
    (∑ i : ι, QuantumYield.quantumYield Nagg i) = 1 := by
  have h1 := closed_channel Nsol i₀ kr Bsol kB T hkr hBsol
  have h2 := closed_channel Nagg i₀ kr Bagg kB T hkr hBagg
  refine ⟨?_, ?_, QuantumYield.sum_quantumYield_eq_one Nsol,
    QuantumYield.sum_quantumYield_eq_one Nagg⟩
  · rw [h1.1, h2.1]
  · rw [h1.1, h2.1]
    exact lt_irrefl 1

/-! ## Exclusion point: the bridge premise is not automatic / 排除点：桥前提不是自动成立的 -/

/--
【中文】**排除点（桥前提不是自动成立的）。** 三通道网络不满足桥前提（其余通道速率之和为 2，
而左侧单位参数给出的非辐射速率为 1），并且此时左侧量子产额 $1/2$ 与右侧辐射通道产率 $1/3$
确实不同：两侧在桥前提失效时是可区分的。

[English] **Exclusion point (the bridge premise is not automatic).** The three-channel network
violates the bridge premise (the sum of the remaining channel rates is 2, while the left
nonradiative rate at unit parameters is 1), and then the left quantum yield $1/2$ really differs
from the right radiative channel yield $1/3$: the two sides are distinguishable when the bridge
premise fails.
-/
theorem three_channel_not_bridged :
    ¬ bridgePremise threeChannel 0 1 1 0 1 1 ∧
      RACI.quantumYield 1 (RACI.nonradiativeRate 1 0 1 1) ≠
        QuantumYield.quantumYield threeChannel 0 := by
  constructor
  · intro h
    have h2 := h.2
    unfold nonradiativeRateOf at h2
    rw [threeChannel_rest, nonradiativeRate_unit_zero] at h2
    norm_num at h2
  · rw [nonradiativeRate_unit_zero]
    have hleft : RACI.quantumYield 1 1 = 1 / 2 := by
      unfold RACI.quantumYield
      norm_num
    have hright : QuantumYield.quantumYield threeChannel 0 = 1 / 3 := by
      unfold QuantumYield.quantumYield
      rw [threeChannel_totalRate]
      have h0 : threeChannel.rate 0 = 1 := rfl
      rw [h0]
    rw [hleft, hright]
    norm_num

/-! ## Concrete witnesses / 非空具体见证 -/

/--
【中文】溶液相的具体双通道网络：$k_r=A_{nr}=k_B=T=1$，可达势垒 $B_{\mathrm{sol}}=0$。

[English] The concrete two-channel network of the solution state: $k_r=A_{nr}=k_B=T=1$ and access
barrier $B_{\mathrm{sol}}=0$.
-/
noncomputable def solutionNetwork : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetworkOf 1 1 0 1 1 one_pos one_pos

/--
【中文】聚集相的具体双通道网络：$k_r=A_{nr}=k_B=T=1$，可达势垒 $B_{\mathrm{agg}}=1$。

[English] The concrete two-channel network of the aggregate state: $k_r=A_{nr}=k_B=T=1$ and access
barrier $B_{\mathrm{agg}}=1$.
-/
noncomputable def aggregateNetwork : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetworkOf 1 1 1 1 1 one_pos one_pos

/--
【中文】**非空见证（主声明）。** 单位归一化参数下，两个具体双通道网络满足桥前提，主声明的
严格结论成立，且溶液相辐射通道产率为 $1/2$、两个通道产率之和为 1。

[English] **Non-vacuity witness (main declaration).** At unit-normalized parameters the two
concrete two-channel networks satisfy the bridge premise, the strict conclusion of the main
declaration holds, the solution radiative channel yield is $1/2$ and the two channel yields sum
to 1.
-/
theorem witness_unit_params :
    bridgePremise solutionNetwork 0 1 1 0 1 1 ∧
    bridgePremise aggregateNetwork 0 1 1 1 1 1 ∧
    QuantumYield.quantumYield solutionNetwork 0 < QuantumYield.quantumYield aggregateNetwork 0 ∧
    QuantumYield.quantumYield solutionNetwork 0 = 1 / 2 ∧
    QuantumYield.quantumYield solutionNetwork 0 + QuantumYield.quantumYield solutionNetwork 1 = 1 := by
  have hBsol : bridgePremise solutionNetwork 0 1 1 0 1 1 :=
    twoChannelNetworkOf_bridge 1 1 0 1 1 one_pos one_pos
  have hBagg : bridgePremise aggregateNetwork 0 1 1 1 1 1 :=
    twoChannelNetworkOf_bridge 1 1 1 1 1 one_pos one_pos
  refine ⟨hBsol, hBagg, ?_, ?_, ?_⟩
  · exact yield_strict_of_barrier 1 1 1 1 0 1 one_pos one_pos one_pos one_pos zero_lt_one 0
      solutionNetwork aggregateNetwork hBsol hBagg
  · rw [← quantumYield_eq_of_bridge solutionNetwork 0 1 1 0 1 1 hBsol, nonradiativeRate_unit_zero]
    unfold RACI.quantumYield
    norm_num
  · rw [← Fin.sum_univ_two]
    exact QuantumYield.sum_quantumYield_eq_one solutionNetwork

/--
【中文】**见证（候选空间与右侧自身的具体网络相交）。** 右侧工件自带的具体网络
`QuantumYield.twoChannel`（速率 1 与 2）满足桥前提，参数为 $k_r=1$、$A_{nr}=2$、$B=0$、
$k_B=T=1$。

[English] **Witness (the candidate space meets the right endpoint's own concrete network).** The
concrete network `QuantumYield.twoChannel` of the right artifact (rates 1 and 2) satisfies the
bridge premise with $k_r=1$, $A_{nr}=2$, $B=0$ and $k_B=T=1$.
-/
theorem witness_right_twoChannel :
    bridgePremise QuantumYield.twoChannel 0 1 2 0 1 1 := by
  constructor
  · simp [radiativeRateOf, QuantumYield.twoChannel]
  · unfold nonradiativeRateOf
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin 2))
      QuantumYield.twoChannel.rate (Finset.mem_univ 0)).symm
    have htot : (∑ j : Fin 2, QuantumYield.twoChannel.rate j) = 3 := by
      rw [Fin.sum_univ_two]
      simp [QuantumYield.twoChannel]
      norm_num
    have h0 : QuantumYield.twoChannel.rate 0 = 1 := by
      simp [QuantumYield.twoChannel]
    have hrest :
        (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, QuantumYield.twoChannel.rate j) = 2 := by
      linarith
    rw [hrest]
    unfold RACI.nonradiativeRate
    simp

/--
【中文】**见证（相容性边界非空）。** $k_r=1$、$A_{nr}=0$ 的双通道网络满足桥前提，其辐射通道
产率为 1，全部通道产率之和仍为 1。

[English] **Witness (the compatibility boundary is inhabited).** The two-channel network with
$k_r=1$ and $A_{nr}=0$ satisfies the bridge premise, its radiative channel yield is 1 and the sum
of all channel yields is still 1.
-/
theorem witness_closed_channel :
    bridgePremise (twoChannelNetwork 1 0 one_pos le_rfl) 0 1 0 0 1 1 ∧
    QuantumYield.quantumYield (twoChannelNetwork 1 0 one_pos le_rfl) 0 = 1 ∧
    (∑ i : Fin 2, QuantumYield.quantumYield (twoChannelNetwork 1 0 one_pos le_rfl) i) = 1 := by
  have hB : bridgePremise (twoChannelNetwork 1 0 one_pos le_rfl) 0 1 0 0 1 1 :=
    ⟨twoChannelNetwork_rate_zero 1 0 one_pos le_rfl, by
      unfold nonradiativeRateOf
      rw [twoChannelNetwork_rest 1 0 one_pos le_rfl]
      unfold RACI.nonradiativeRate
      simp⟩
  refine ⟨hB, (closed_channel (twoChannelNetwork 1 0 one_pos le_rfl) 0 1 0 1 1 one_pos hB).1,
    QuantumYield.sum_quantumYield_eq_one (twoChannelNetwork 1 0 one_pos le_rfl)⟩

end ChemRelation
