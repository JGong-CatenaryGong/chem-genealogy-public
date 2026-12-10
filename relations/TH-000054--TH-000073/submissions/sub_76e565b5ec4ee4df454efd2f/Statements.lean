/-
  ChemRelation — statements and primary result for the relation between
  TH-000054 LCAO Molecular-Orbital Theory and Bond Order (LCAO分子轨道理论与键级)
  and TH-000073 Kohn–Sham Density-Functional Theory (Kohn–Sham密度泛函理论).

  【中文】主结果 `ChemRelation.Result` 在共享的有限配点模型上组合两侧的
  具体声明：
  * 右端配点 Kohn–Sham 本征方程 `SampledEigen` 与左端
    `LCAO.Secular (H M) (S M) ε c` 等价（桥前提 `BridgeLinear`）；
  * 由左端已接受的 `LCAO.stationary_iff_secular`，它也与
    `LCAO.Stationary (LCAO.residual ...)` 等价；
  * 右端完整的单占据 `KSDFT.selfConsistent` 蕴含配点本征方程。
  次要结果 `ChemRelation.ShiftCorrespondence` 给出常数势平移在两侧的精确
  对应：右端 `KSDFT.potential_shift_iff` 与左端 `Secular` 的
  `H ↦ H + sS`、`E ↦ E + s` 不变性由配点矩阵映射 `H_shift` 连接。

  【English】The primary result `ChemRelation.Result` composes the concrete
  declarations of both endpoints on the shared finite-collocation model:
  * the right sampled Kohn–Sham eigen-equation `SampledEigen` is equivalent
    to the left `LCAO.Secular (H M) (S M) ε c` (bridge premise `BridgeLinear`);
  * by the accepted left `LCAO.stationary_iff_secular`, it is also equivalent
    to `LCAO.Stationary (LCAO.residual ...)`;
  * full one-occupied-index right `KSDFT.selfConsistent` implies the sampled
    eigen-equation.
  The secondary result `ChemRelation.ShiftCorrespondence` gives the exact
  correspondence of constant potential shifts: the right
  `KSDFT.potential_shift_iff` and the left `Secular` invariance
  `H ↦ H + sS`, `E ↦ E + s` are connected by the collocation matrix map
  `H_shift`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.Witness

namespace ChemRelation

open FiniteBasisData
open scoped BigOperators ComplexConjugate

/-- 【中文】**主关系陈述**：在有限配点模型 `M` 与桥前提 `BridgeLinear M`
下，右端配点 Kohn–Sham 本征方程、左端久期方程和左端变分稳定条件描述
同一个单轨道方程；右端完整自洽性给出该方程的一个充分来源。

[English] **Primary relation statement**: on the finite-collocation model `M`
and the bridge premise `BridgeLinear M`, the right sampled Kohn–Sham
eigen-equation, the left secular equation and the left variational
stationarity condition describe the same one-orbital equation; full right
self-consistency is a sufficient source of that equation. -/
def OrbitalEquationStatement (M : FiniteBasisData) : Prop :=
  (SampledEigen M ↔
    LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c) ∧
  (SampledEigen M ↔
    LCAO.Stationary (LCAO.residual (H M) (S M) (M.eps : ℂ) M.c)) ∧
  (KSSelfConsistent M → SampledEigen M)

/-- 【中文】**主结果**：桥前提 `BridgeLinear M` 下，配点 Kohn–Sham 本征方程
与左端 `Secular`/`Stationary` 等价，且右端完整自洽性蕴含它。
[English] **Primary result**: under `BridgeLinear M`, the sampled Kohn–Sham
eigen-equation is equivalent to the left `Secular`/`Stationary`, and full
right self-consistency implies it. -/
theorem Result (M : FiniteBasisData) (hlin : BridgeLinear M) :
    OrbitalEquationStatement M := by
  refine ⟨?_, ?_, ?_⟩
  · exact sampledEigen_iff_secular M hlin
  · exact sampledEigen_iff_stationary M hlin
  · exact ksSelfConsistent_sampledEigen M

/-- 【中文】**平移对应陈述**：同时把右端 `v_xc` 与 `ε` 平移 `s` 保持完整
Kohn–Sham 自洽性；配点哈密顿矩阵恰好平移 `s S`；左端 `Secular` 在
`H ↦ H + sS`、`E ↦ E + s` 下不变。

[English] **Shift correspondence statement**: shifting the right `v_xc` and
`ε` together by `s` preserves full Kohn–Sham self-consistency; the
collocation Hamiltonian matrix shifts exactly by `s S`; and the left
`Secular` is invariant under `H ↦ H + sS`, `E ↦ E + s`. -/
def ShiftStatement (M : FiniteBasisData) : Prop :=
  (∀ s : ℝ, KSSelfConsistent (M.shift s) ↔ KSSelfConsistent M) ∧
  (∀ s : ℝ, H (M.shift s) =
    fun μ ν => H M μ ν + (s : ℂ) * S M μ ν) ∧
  (∀ s : ℝ,
    LCAO.Secular (fun μ ν => H M μ ν + (s : ℂ) * S M μ ν) (S M)
        ((M.eps : ℂ) + (s : ℂ)) M.c ↔
      LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c)

/-- 【中文】**平移对应结果**：两侧的常数势平移不变性在配点桥下精确对应。
[English] **Shift correspondence result**: the constant potential-shift
invariances of the two sides correspond exactly under the collocation bridge. -/
theorem ShiftCorrespondence (M : FiniteBasisData) : ShiftStatement M := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact ksSelfConsistent_shift_iff M s
  · intro s
    funext μ ν
    exact H_shift M s μ ν
  · intro s
    exact secular_shift_iff M s

/-- 【中文】**占据平衡的有限基解码**：右端主定理 `KSDFT.occupied_balance`
在单占据指标与桥前提下给出
`ε |ψ(p)|² = (-1/2 ∑_ν c_ν lap φ_ν(p)) conj ψ(p) + V(p) ρ(p)`。
这把右端的具体主声明与左端 `LCAO.expand` 的有限展开显式组合起来。
[English] **Finite-basis decoding of the occupation balance**: the right main
theorem `KSDFT.occupied_balance`, under the one-occupied-index bridge and the
bridge premise, gives
`ε |ψ(p)|² = (-1/2 ∑_ν c_ν lap φ_ν(p)) conj ψ(p) + V(p) ρ(p)`.
This explicitly composes the concrete right main declaration with the left
`LCAO.expand` finite expansion. -/
theorem OccupiedBalanceExpands (M : FiniteBasisData) (hlin : BridgeLinear M)
    (hsc : KSSelfConsistent M) (p : KSDFT.Space) :
    (M.eps : ℂ) * (Complex.normSq (orbital M p) : ℂ) =
      ((-(1 / 2 : ℂ) * (∑ ν, M.c ν * M.lap (M.phi ν) p)) *
          conj (orbital M p)) +
      ((M.ext p + M.vj M.rho p + M.vxc M.rho p : ℝ) : ℂ) * (M.rho p : ℂ) :=
  occupied_balance_expand M hlin hsc p

/-- 【中文】**非空具体见证**：二维指示函数配点模型 `witnessData` 满足桥
前提并使主结果成立。该模型的两个配点处 `ψ = 1`，轨道能量为 `-1/2`。
[English] **Non-empty concrete witness**: the two-node indicator collocation
model `witnessData` satisfies the bridge premise and makes the primary result
hold.  At both nodes `ψ = 1`, and the orbital energy is `-1/2`. -/
theorem Witness : OrbitalEquationStatement witnessData :=
  Result witnessData witness_bridge

/-- 【中文】具体见证还满足右端完整的单占据 Kohn–Sham 自洽性。
[English] The concrete witness also satisfies full one-occupied-index
Kohn–Sham self-consistency. -/
theorem Witness_selfConsistent : KSSelfConsistent witnessData :=
  witness_selfConsistent

/-- 【中文】具体见证的非零轨道值，说明主结果不是空前提下的恒真式。
[English] The nonzero orbital values of the concrete witness show that the
primary result is not vacuous. -/
theorem Witness_values : wOrbital node0 = 1 ∧ wOrbital node1 = 1 :=
  witness_values

/-- 【中文】**可区分性见证**：当桥前提 `BridgeLinear` 失效时，两个理论在
配点模型内可区分；存在右端配点方程成立但左端久期方程失败的模型，也存在
左端久期方程成立但右端配点方程失败的模型。
[English] **Distinguishability witness**: when the bridge premise
`BridgeLinear` fails, the two theories are distinguishable inside the
collocation model; there are models satisfying the right sampled equation but
not the left secular equation, and vice versa. -/
theorem DistinguishableWithoutBridge : 
    (∃ M : FiniteBasisData, ¬ BridgeLinear M ∧ SampledEigen M ∧
      ¬ LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c) ∧
    (∃ M : FiniteBasisData, ¬ BridgeLinear M ∧
      LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c ∧ ¬ SampledEigen M) :=
  BridgeFailureDistinguishes

end ChemRelation
