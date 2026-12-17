/-
  Main declarations for the relation between TH-000238 (Preformed Dimer
  Mass-Action Population Model) and TH-000239 (Dynamic Excimer Formation and
  Delayed Long-Wavelength Emission).

  [English] The relation is a conditional composition, not a model or result
  equivalence.  The left theory supplies the equilibrium ground-state monomer
  concentration `m = monomerConc K C`; the right theory treats that
  concentration as a constant parameter and uses the effective pseudo-first-
  order rate `k_f[M]`.  Under the explicit bridge `M = m`, the right dynamic-
  excimer theorem holds at `kfM = k_f M`, the initial formation slope is
  `N_0 k_f M`, and it strictly increases with the left total concentration `C`.
  The left ground-state dimer `D` is not identified with the right excited
  excimer `N_D`; the boundary lemma shows their initial populations are
  incompatible at `t = 0`.

  [中文] 本关系是条件组合，而不是模型等价或结果等价。左工件提供基态单体的
  平衡浓度 `m = monomerConc K C`；右工件把该浓度视为常数参数并使用有效伪一级
  速率 `k_f[M]`。在显式桥 `M = m` 下，右工件动态激基缔合物定理在
  `kfM = k_f M` 处成立，初始形成斜率为 `N_0 k_f M`，且该斜率随左工件总浓度
  `C` 严格增大。左工件基态二聚体 `D` 不与右工件激发态激基缔合物 `N_D` 认同；
  边界引理表明二者在 `t = 0` 的布居不相容。
-/
import Proofs

namespace ChemRelation

open DIMEREQ EXCIMERKIN

noncomputable section

/-- **Main declaration.**  Conditional composition of the left preformed-dimer
mass-action equilibrium with the right dynamic-excimer kinetics.  For positive
`K`, `C`, `k_f`, `N_0`, `k_M`, `k_D`, if the right constant ground-state
monomer concentration `M` is identified with the left equilibrium monomer
concentration `monomerConc K C`, then the left positive equilibrium holds at
`(M, dimerConc K C)`, the right dynamic-excimer theorem holds at the effective
formation rate `k_f M`, the initial excimer slope is `N_0 k_f M`, and that slope
is strictly increasing in `C`.

  **主声明。** 左工件预形成二聚体质量作用平衡与右工件动态激基缔合物动力学的
  条件组合。对正的 `K`、`C`、`k_f`、`N_0`、`k_M`、`k_D`，若右工件常数基态单体
  浓度 `M` 与左工件平衡单体浓度 `monomerConc K C` 认同，则左工件正平衡在
  `(M, dimerConc K C)` 处成立，右工件动态激基缔合物定理在有效形成速率
  `k_f M` 处成立，初始激基缔合物斜率为 `N_0 k_f M`，且该斜率随 `C` 严格递增。 -/
theorem Result (K C kf M N0 kM kD : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hkf : 0 < kf)
    (hM : M = DIMEREQ.monomerConc K C)
    (hN0 : 0 < N0) (hkM : 0 < kM) (hkD : 0 < kD) :
    RelationStatement K C kf M N0 kM kD :=
  result K C kf M N0 kM kD hK hC hkf hM hN0 hkM hkD

/-- **Boundary/exclusion lemma.**  The left ground-state preformed dimer `D` has
strictly positive equilibrium concentration, whereas every right dynamic-excimer
solution has `N_D(0) = 0`.  Hence the preformed ground-state dimer cannot be
identified with the initial excited-excimer population: any such identification
would force a positive number to equal zero.  This is the formal reason the
relation cannot be upgraded to a model equivalence identifying `D` and `N_D`.

  **边界/排除引理。** 左工件基态预形成二聚体 `D` 的平衡浓度严格为正，而右工件
  任意动态激基缔合物解满足 `N_D(0) = 0`。因此基态预形成二聚体不能与初始激发态
  激基缔合物布居认同：任何这样的认同都会迫使一个正数等于零。这正是本关系不能
  升级为认同 `D` 与 `N_D` 的模型等价的形式化原因。 -/
theorem preformedDimer_not_excimer (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (N0 kM kfM kD : ℝ) (NM ND : ℝ → ℝ)
    (hSol : EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND) :
    DIMEREQ.dimerConc K C ≠ ND 0 := by
  intro hEq
  have hd : 0 < DIMEREQ.dimerConc K C := DIMEREQ.dimerConc_pos hK hC
  have h0 : ND 0 = 0 := hSol.2.2.2
  rw [h0] at hEq
  linarith

namespace Witness

/-- **Non-empty concrete witness.**  At the left parameters `K = 1`, `C = 1`
the equilibrium monomer and dimer concentrations are `1/2` and `1/4`; with
`k_f = 1`, `M = 1/2`, `N_0 = k_M = 1`, and `k_D = 2` the right dynamic-excimer
theorem holds at `kfM = 1/2` with `Γ = 3/2 ≠ 2`.  The initial slope is `1/2`.
This instantiates the full relation statement, proving non-vacuity.

  **非空具体见证。** 在左工件参数 `K = 1`、`C = 1` 处，平衡单体与二聚体浓度
  分别为 `1/2` 与 `1/4`；取 `k_f = 1`、`M = 1/2`、`N_0 = k_M = 1`、
  `k_D = 2`，右工件动态激基缔合物定理在 `kfM = 1/2`、`Γ = 3/2 ≠ 2` 处成立，
  初始斜率为 `1/2`。这实例化了完整关系陈述，证明非空性。 -/
theorem witness_Result : RelationStatement 1 1 1 (1 / 2) 1 1 2 :=
  result 1 1 1 (1 / 2) 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    DIMEREQ.witness_monomerConc_one.symm (by norm_num) (by norm_num) (by norm_num)

/-- The concrete witness has exact equilibrium values and initial slope:
`monomerConc 1 1 = 1/2`, `dimerConc 1 1 = 1/4`, and
`composedInitialSlope 1 1 1 1 = 1/2`. -/
theorem witness_values :
    DIMEREQ.monomerConc 1 1 = 1 / 2 ∧
    DIMEREQ.dimerConc 1 1 = 1 / 4 ∧
    composedInitialSlope 1 1 1 1 = 1 / 2 := by
  refine ⟨DIMEREQ.witness_monomerConc_one, DIMEREQ.witness_dimerConc_one, ?_⟩
  unfold composedInitialSlope composedFormationRate groundStateMonomer
  rw [DIMEREQ.witness_monomerConc_one]
  norm_num

/-- The right nondegenerate dynamic-excimer statement holds at the concrete
witness parameters `N_0 = k_M = 1`, `kfM = 1` (i.e. `k_f M = 1 * (1/2) = 1/2`),
and `k_D = 2`. -/
theorem witness_dynamics :
    EXCIMERKIN.ExcimerNondegStatement 1 1
      (1 * DIMEREQ.monomerConc 1 1) 2 := by
  have h := witness_Result
  unfold RelationStatement at h
  rcases h with ⟨_, _, _, _, _, _, _, hNon, _, _, _⟩
  have hne : EXCIMERKIN.gamma 1 (1 * (1 / 2 : ℝ)) ≠ 2 := by
    norm_num [EXCIMERKIN.gamma]
  simpa [DIMEREQ.witness_monomerConc_one] using hNon hne

/-- The composed initial slope strictly increases from `C = 1` to `C = 3` at
`K = k_f = N_0 = 1`, where the left equilibrium monomer concentration rises
from `1/2` to `1`. -/
theorem witness_initial_slope_monotone :
    composedInitialSlope 1 1 1 1 < composedInitialSlope 1 1 1 3 := by
  have h := composedInitialSlope_lt_of_lt (N0 := 1) (kf := 1) (K := 1)
    (C₁ := 1) (C₂ := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using h

/-- The boundary exclusion is witnessed at `K = C = 1` and a concrete right
solution: the positive left dimer concentration `1/4` is not the zero initial
excimer population. -/
theorem witness_boundary (N0 kM kfM kD : ℝ) (NM ND : ℝ → ℝ)
    (hSol : EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND) :
    DIMEREQ.dimerConc 1 1 ≠ ND 0 :=
  preformedDimer_not_excimer 1 1 (by norm_num) (by norm_num)
    N0 kM kfM kD NM ND hSol

end Witness

end

end ChemRelation
