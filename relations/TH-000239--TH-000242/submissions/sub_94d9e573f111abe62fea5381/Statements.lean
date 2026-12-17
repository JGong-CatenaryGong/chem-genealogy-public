/-
  Statements, non-empty concrete witnesses and compatibility boundary lemmas
  for the relation between TH-000239 (EXCIMERKIN) and TH-000242 (ESIPT).

  TH-000239 与 TH-000242 关系的声明、非空具体见证与相容性边界引理。
-/
import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Filter

open scoped Topology

namespace ChemRelation

/-- **Primary relation declaration.**  Under the explicit bridge premise
`ChemRelation.bridgePremise p kM kfM kD` (rate alignment `kM = p.k_N`,
`kfM = p.k_PT`, `kD = p.k_T`) and `0 < N0`, the accepted TH-000239
(EXCIMERKIN) and TH-000242 (ESIPT) formalizations are model-equivalent on
the irreversible two-state network and their principal results transfer as
packaged in `ResultStatement`.

**主关系声明。** 在显式桥前提 `ChemRelation.bridgePremise p kM kfM kD`
（速率对齐 `kM = p.k_N`、`kfM = p.k_PT`、`kD = p.k_T`）与 `0 < N0` 下，
已接受工件 TH-000239（EXCIMERKIN）与 TH-000242（ESIPT）在不可逆两态网络上
模型内等价，其主要结果按 `ResultStatement` 所打包的方式互相迁移。 -/
theorem Result (p : ESIPT.Params) (kM kfM kD N0 : ℝ)
    (hbridge : bridgePremise p kM kfM kD) (hN0 : 0 < N0) :
    ResultStatement p kM kfM kD N0 :=
  result p kM kfM kD N0 hbridge hN0

namespace Witness

/-- Degenerate ESIPT witness parameter record `k_N = k_PT = 1`, `k_T = 2`,
for which `Γ = 2 = k_T`.

简并 ESIPT 见证参数记录：`k_N = k_PT = 1`、`k_T = 2`，此时 `Γ = 2 = k_T`。 -/
def witnessParamsDeg : ESIPT.Params where
  k_N := 1
  k_PT := 1
  k_T := 2
  hN := by norm_num
  hPT := by norm_num
  hT := by norm_num

/-- The principal witness: left parameters `kM = kfM = kD = 1` align with
`ESIPT.witnessParams` (`k_N = k_PT = k_T = 1`), with `N0 = 1`.

主见证：左参数 `kM = kfM = kD = 1` 与 `ESIPT.witnessParams`
（`k_N = k_PT = k_T = 1`）对齐，`N0 = 1`。 -/
theorem witness_bridge :
    bridgePremise ESIPT.witnessParams 1 1 1 := by
  unfold bridgePremise
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ESIPT.witnessParams]

/-- Non-empty concrete witness: the primary relation instantiated at
`p = ESIPT.witnessParams`, `kM = kfM = kD = 1`, `N0 = 1`.

非空具体见证：在 `p = ESIPT.witnessParams`、`kM = kfM = kD = 1`、`N0 = 1`
上实例化主关系。 -/
theorem witness_Result :
    ResultStatement ESIPT.witnessParams 1 1 1 1 :=
  Result ESIPT.witnessParams 1 1 1 1 witness_bridge (by norm_num)

/-- Explicit numerical non-triviality checks at the witness point:
`Γ = 2`, `formationYield 1 1 = 1/2 = branchYield witnessParams`,
peak time `log 2`, peak value `1/4`, the shared terminal value at `t = 1`
is `exp(-1) - exp(-2)`, and `formationYield 1 1 < formationYield 1 2`.

见证点处的显式数值非平凡性检验：`Γ = 2`、
`formationYield 1 1 = 1/2 = branchYield witnessParams`、极大值时刻
`log 2`、极大值 `1/4`、`t = 1` 处共享末端值 `exp(-1) - exp(-2)`，以及
`formationYield 1 1 < formationYield 1 2`。 -/
theorem witness_values :
    EXCIMERKIN.gamma 1 1 = 2 ∧
    formationYield 1 1 = 1 / 2 ∧
    EXCIMERKIN.excimerPeakTime 1 1 1 = Real.log 2 ∧
    EXCIMERKIN.excimerPopulationNondeg 1 1 1 1 (Real.log 2) = 1 / 4 ∧
    ESIPT.tautomerPop ESIPT.witnessParams 1 1 =
      Real.exp (-1) - Real.exp (-2) ∧
    EXCIMERKIN.excimerPopulationNondeg 1 1 1 1 1 =
      Real.exp (-1) - Real.exp (-2) ∧
    formationYield 1 1 < formationYield 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [EXCIMERKIN.gamma]
  · rw [formationYield_eq_branchYield witness_bridge]
    exact ESIPT.witness_branchYield
  · exact (EXCIMERKIN.witness_peak_time).1
  · exact EXCIMERKIN.witness_peak_value
  · exact ESIPT.witness_tautomerPop_one
  · have h := congrFun
      (funext (excimerPopulationNondeg_eq_tautomerPop witness_bridge 1)) 1
    rw [h]
    exact ESIPT.witness_tautomerPop_one
  · exact isotope_formationYield (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)

/-- The transferred unique-maximum theorem at the witness point:
`ESIPT.tautomerPop ESIPT.witnessParams 1` has a unique global maximum at
`log 2`.

见证点处迁移后的唯一极大值定理：`ESIPT.tautomerPop ESIPT.witnessParams 1`
在 `log 2` 处取得唯一全局最大值。 -/
theorem witness_unique_maximum :
    EXCIMERKIN.HasUniqueMaximum (ESIPT.tautomerPop ESIPT.witnessParams 1)
      (Real.log 2) := by
  have h := unique_maximum_transfer witness_bridge (N0 := 1)
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num [ESIPT.Γ, ESIPT.witnessParams])
  have hpeak : EXCIMERKIN.excimerPeakTime 1 1 1 = Real.log 2 :=
    (EXCIMERKIN.witness_peak_time).1
  rw [← hpeak]
  exact h.2.1

/-- Boundary witness: when the bridge fails (`kfM = 2` while
`ESIPT.witnessParams.k_PT = 1`), the two models are distinguishable: at
`t = 1` the left intermediate trajectory is `exp(-3)` while the right normal
trajectory is `exp(-2)`.  Thus the bridge premise is a genuine extra
hypothesis, and the two sides are not interchangeable without it.

边界见证：桥前提失效时（`kfM = 2` 而 `ESIPT.witnessParams.k_PT = 1`），
两侧可区分：在 `t = 1` 处左中间物种轨迹为 `exp(-3)`，而右正常形轨迹为
`exp(-2)`。因此桥前提是真正的额外假设，桥失效时两侧不可互换。 -/
theorem boundary_mapping_fails :
    ¬ bridgePremise ESIPT.witnessParams 1 2 1 ∧
    (∃ t : ℝ,
      EXCIMERKIN.monomerPopulation 1 1 2 t ≠
        ESIPT.normalPop ESIPT.witnessParams 1 t) := by
  constructor
  · intro h
    have hkf : (2 : ℝ) = ESIPT.witnessParams.k_PT := h.2.1
    norm_num [ESIPT.witnessParams] at hkf
  · refine ⟨1, ?_⟩
    have hleft : EXCIMERKIN.monomerPopulation 1 1 2 1 = Real.exp (-3) := by
      norm_num [EXCIMERKIN.monomerPopulation, EXCIMERKIN.gamma]
    have hright : ESIPT.normalPop ESIPT.witnessParams 1 1 = Real.exp (-2) := by
      norm_num [ESIPT.normalPop, ESIPT.Γ, ESIPT.witnessParams]
    rw [hleft, hright]
    exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))

/-- Boundary witness: the left degenerate branch `Γ = k_D` lies outside the
right formalization's nondegenerate domain `Γ ≠ k_T` (assumption A6).  With
`k_N = k_PT = 1`, `k_T = 2` (`Γ = 2 = k_T`), the right totalized formula
`ESIPT.tautomerPop` evaluates to `0` at `t = 1`, whereas the left degenerate
formula has the strictly positive value `exp(-2)`.  Hence the left degenerate
branch is a genuine extension not covered by the right formalization; there
is no contradiction because the right theorems explicitly assume `Γ ≠ k_T`.

边界见证：左工件简并分支 `Γ = k_D` 位于右工件非简并适用域 `Γ ≠ k_T`
（假设 A6）之外。取 `k_N = k_PT = 1`、`k_T = 2`（`Γ = 2 = k_T`），右工件
完备化除法公式 `ESIPT.tautomerPop` 在 `t = 1` 处取值为 `0`，而左简并公式取
严格正值 `exp(-2)`。因此左简并分支是右工件未覆盖的扩张；由于右定理显式假设
`Γ ≠ k_T`，两者并无矛盾。 -/
theorem boundary_degenerate_not_covered :
    ESIPT.Γ witnessParamsDeg = witnessParamsDeg.k_T ∧
    ESIPT.tautomerPop witnessParamsDeg 1 1 = 0 ∧
    0 < EXCIMERKIN.excimerPopulationDeg 1 1 (EXCIMERKIN.gamma 1 1) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [ESIPT.Γ, witnessParamsDeg]
  · norm_num [ESIPT.tautomerPop, ESIPT.Γ, witnessParamsDeg]
  · norm_num [EXCIMERKIN.excimerPopulationDeg, EXCIMERKIN.gamma]
    positivity

end Witness

end ChemRelation
