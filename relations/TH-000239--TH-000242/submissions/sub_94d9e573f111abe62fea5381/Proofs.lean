/-
  Proofs for the relation between TH-000239 (EXCIMERKIN: Dynamic Excimer
  Formation and Delayed Long-Wavelength Emission) and TH-000242 (ESIPT:
  Excited-State Intramolecular Proton Transfer Population and
  Isotope-Dependent Yield).

  Both accepted artifacts formalize the same irreversible two-state
  first-order population network

    X' = -(a + b) X,   Y' = b X - c Y,   X(0) = N0,   Y(0) = 0,

  with left names `(X, Y, a, b, c) = (N_M, N_D, kM, kfM, kD)` and right names
  `(X, Y, a, b, c) = (N, T, k_N, k_PT, k_T)`.  Under the explicit bridge
  premise `bridgePremise p kM kfM kD` (rate alignment), this file proves:

  * `gamma_eq`, `formationYield_eq_branchYield`: the rate combinations and
    branch yields coincide;
  * `monomerPopulation_eq_normalPop`,
    `excimerPopulationNondeg_eq_tautomerPop`: the closed-form trajectories
    coincide pointwise;
  * `isExcimerSolution_iff_rightSolution`: the two ODE predicates agree;
  * `right_solution_unique`, `right_solution_exists`: the right ODE system
    inherits solution uniqueness and existence from the left theorems;
  * `delayed_onset_transfer`, `formation_then_decay_transfer`: delayed onset
    and formation-then-decay transfer between the two interfaces;
  * `unique_maximum_transfer`: the left unique-maximum theorem transfers to
    the right tautomer trajectory;
  * `integrated_flux_transfer`, `photon_count_transfer`: the right integrated
    yield, emitted-photon-count and isotope results transfer to the left
    excimer model;
  * `degenerate_branch_form`: the left degenerate `Γ = k_D` formula in the
    right parameter language;
  * `result`: the bundled primary relation theorem.

  此处证明 TH-000239 与 TH-000242 在显式桥前提 `bridgePremise p kM kfM kD`
  下的模型内等价：速率组合与分支产率一致、闭式轨迹逐点一致、ODE 谓词等价、
  右系统继承左工件的解唯一性与存在性、延迟形成与“先形成后衰减”互相迁移、
  左唯一极大值定理迁移到右互变异构形轨迹、右积分产率/光子数/同位素比较
  迁移到左激基缔合物模型，以及左简并分支在右参数语言中的形式。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Filter

open scoped Topology

namespace ChemRelation

open EXCIMERKIN ESIPT

/-- Bridge unpacking: the left monomer-loss rate equals the right normal-state
loss rate and the right total rate `Γ p` equals the left `gamma kM kfM`.

桥前提解包：左单体损失速率等于右正常形损失速率，且右总速率 `Γ p` 等于左
`gamma kM kfM`。 -/
theorem bridgePremise_gamma {p : ESIPT.Params} {kM kfM kD : ℝ}
    (h : bridgePremise p kM kfM kD) :
    EXCIMERKIN.gamma kM kfM = ESIPT.Γ p := by
  unfold EXCIMERKIN.gamma ESIPT.Γ
  rw [h.1, h.2.1]

/-- Bridge unpacking: `kM = p.k_N`.
桥前提解包：`kM = p.k_N`。 -/
theorem bridgePremise_kM {p : ESIPT.Params} {kM kfM kD : ℝ}
    (h : bridgePremise p kM kfM kD) : kM = p.k_N :=
  h.1

/-- Bridge unpacking: `kfM = p.k_PT`.
桥前提解包：`kfM = p.k_PT`。 -/
theorem bridgePremise_kfM {p : ESIPT.Params} {kM kfM kD : ℝ}
    (h : bridgePremise p kM kfM kD) : kfM = p.k_PT :=
  h.2.1

/-- Bridge unpacking: `kD = p.k_T`.
桥前提解包：`kD = p.k_T`。 -/
theorem bridgePremise_kD {p : ESIPT.Params} {kM kfM kD : ℝ}
    (h : bridgePremise p kM kfM kD) : kD = p.k_T :=
  h.2.2

/-- Rate-combination alignment under the bridge:
`EXCIMERKIN.gamma kM kfM = ESIPT.Γ p`.

桥前提下的速率组合对齐：`EXCIMERKIN.gamma kM kfM = ESIPT.Γ p`。 -/
theorem gamma_eq {p : ESIPT.Params} {kM kfM kD : ℝ}
    (h : bridgePremise p kM kfM kD) :
    EXCIMERKIN.gamma kM kfM = ESIPT.Γ p :=
  bridgePremise_gamma h

/-- Branch-yield alignment under the bridge:
`formationYield kM kfM = ESIPT.branchYield p`.

桥前提下的分支产率对齐：
`formationYield kM kfM = ESIPT.branchYield p`。 -/
theorem formationYield_eq_branchYield {p : ESIPT.Params}
    {kM kfM kD : ℝ} (h : bridgePremise p kM kfM kD) :
    formationYield kM kfM = ESIPT.branchYield p := by
  unfold formationYield EXCIMERKIN.gamma ESIPT.branchYield ESIPT.Γ
  rw [h.1, h.2.1]

/-- Pointwise alignment of the intermediate-species trajectories:
`EXCIMERKIN.monomerPopulation N0 kM kfM t = ESIPT.normalPop p N0 t`.

中间物种轨迹逐点对齐：
`EXCIMERKIN.monomerPopulation N0 kM kfM t = ESIPT.normalPop p N0 t`。 -/
theorem monomerPopulation_eq_normalPop {p : ESIPT.Params}
    {kM kfM kD : ℝ} (h : bridgePremise p kM kfM kD) (N0 : ℝ) :
    ∀ t : ℝ,
      EXCIMERKIN.monomerPopulation N0 kM kfM t = ESIPT.normalPop p N0 t := by
  intro t
  unfold EXCIMERKIN.monomerPopulation ESIPT.normalPop
  rw [gamma_eq h]

/-- Pointwise alignment of the terminal-species nondegenerate trajectories:
`EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t = ESIPT.tautomerPop p N0 t`.

末端物种非简并轨迹逐点对齐：
`EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t = ESIPT.tautomerPop p N0 t`。 -/
theorem excimerPopulationNondeg_eq_tautomerPop {p : ESIPT.Params}
    {kM kfM kD : ℝ} (h : bridgePremise p kM kfM kD) (N0 : ℝ) :
    ∀ t : ℝ,
      EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t =
        ESIPT.tautomerPop p N0 t := by
  intro t
  unfold EXCIMERKIN.excimerPopulationNondeg ESIPT.tautomerPop
  rw [gamma_eq h, h.2.1, h.2.2]

/-- Equivalence of the two ODE solution predicates under the bridge:
`EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND ↔ RightSolution p N0 NM ND`.
The only syntactic difference is `-(Γ * x)` versus `-(Γ) * x`, which is an
elementary ring identity.

桥前提下的两个 ODE 解谓词等价：
`EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND ↔ RightSolution p N0 NM ND`。
唯一句法差异是 `-(Γ * x)` 与 `-(Γ) * x`，由初等环恒等式消去。 -/
theorem isExcimerSolution_iff_rightSolution {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (NM ND : ℝ → ℝ) :
    EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND ↔
      RightSolution p N0 NM ND := by
  have hneg : ∀ x : ℝ, -(ESIPT.Γ p * x) = -(ESIPT.Γ p) * x := by
    intro x
    ring
  unfold EXCIMERKIN.IsExcimerSolution RightSolution
  rw [gamma_eq h, h.2.1, h.2.2]
  simp only [hneg]

/-- Uniqueness transfer: under `Γ p ≠ k_T`, every right ODE solution is the
explicit pair `(ESIPT.normalPop p N0, ESIPT.tautomerPop p N0)`, obtained from
the left theorem `EXCIMERKIN.excimer_solution_nondegenerate`.

唯一性迁移：在 `Γ p ≠ k_T` 下，任意右 ODE 解都是显式解对
`(ESIPT.normalPop p N0, ESIPT.tautomerPop p N0)`，由左定理
`EXCIMERKIN.excimer_solution_nondegenerate` 得到。 -/
theorem right_solution_unique {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (hne : ESIPT.Γ p ≠ p.k_T) (NM ND : ℝ → ℝ)
    (hSol : RightSolution p N0 NM ND) :
    NM = ESIPT.normalPop p N0 ∧ ND = ESIPT.tautomerPop p N0 := by
  have hΓne : EXCIMERKIN.gamma kM kfM ≠ kD := by
    intro heq
    apply hne
    rw [← gamma_eq h, ← h.2.2]
    exact heq
  have hL : EXCIMERKIN.IsExcimerSolution N0 kM kfM kD NM ND :=
    (isExcimerSolution_iff_rightSolution h NM ND).2 hSol
  have huniq :=
    EXCIMERKIN.excimer_solution_nondegenerate N0 kM kfM kD hΓne NM ND hL
  constructor
  · rw [huniq.1]
    exact funext (monomerPopulation_eq_normalPop h N0)
  · rw [huniq.2]
    exact funext (excimerPopulationNondeg_eq_tautomerPop h N0)

/-- Existence transfer: the right explicit pair solves the right ODE system
(this is the right interface's `ESIPT.population_ode`).

存在性迁移：右显式解对满足右 ODE 系统（即右接口的
`ESIPT.population_ode`）。 -/
theorem right_solution_exists {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (_h : bridgePremise p kM kfM kD)
    (hN0 : 0 < N0) (hne : ESIPT.Γ p ≠ p.k_T) :
    RightSolution p N0 (ESIPT.normalPop p N0) (ESIPT.tautomerPop p N0) := by
  have hrt := ESIPT.population_ode p N0 hN0 hne
  simpa [RightSolution] using hrt

/-- Delayed-onset transfer: under `Γ p ≠ k_T`, the right terminal species has
zero initial population, initial derivative `N0 * kfM = N0 * p.k_PT`, and
strictly positive initial slope; the derivative value is obtained from the
left theorem `EXCIMERKIN.excimer_delayed_onset_nondegenerate`.

延迟形成迁移：在 `Γ p ≠ k_T` 下，右末端物种初始布居为零、初始导数
`N0 * kfM = N0 * p.k_PT`，初始斜率严格为正；导数取值来自左定理
`EXCIMERKIN.excimer_delayed_onset_nondegenerate`。 -/
theorem delayed_onset_transfer {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (hN0 : 0 < N0) (hne : ESIPT.Γ p ≠ p.k_T) :
    ESIPT.tautomerPop p N0 0 = 0 ∧
    HasDerivAt (ESIPT.tautomerPop p N0) (N0 * kfM) 0 ∧
    0 < N0 * kfM := by
  have hΓne : EXCIMERKIN.gamma kM kfM ≠ kD := by
    intro heq
    apply hne
    rw [← gamma_eq h, ← h.2.2]
    exact heq
  have hleft := EXCIMERKIN.excimer_delayed_onset_nondegenerate
    N0 kM kfM kD hΓne
  have hfun : EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD =
      ESIPT.tautomerPop p N0 :=
    funext (excimerPopulationNondeg_eq_tautomerPop h N0)
  refine ⟨?_, ?_, ?_⟩
  · rw [← excimerPopulationNondeg_eq_tautomerPop h N0 0]
    exact hleft.1
  · rw [← hfun]
    exact hleft.2
  · rw [h.2.1]
    exact mul_pos hN0 p.hPT

/-- Formation-then-decay transfer: the right ESIPT results
`ESIPT.tautomerPop_formation_then_decay` and
`ESIPT.tautomerPop_eventually_deriv_neg` transfer verbatim to the left
excimer trajectory under the bridge (strict positivity for `t > 0`,
convergence to `0` at infinity, and eventually negative terminal derivative).

“先形成后衰减”迁移：在桥下，右工件 ESIPT 结果
`ESIPT.tautomerPop_formation_then_decay` 与
`ESIPT.tautomerPop_eventually_deriv_neg` 逐字迁移到左激基缔合物轨迹
（`t > 0` 严格为正、无穷远趋于 `0`、充分大时间处末端导数严格为负）。 -/
theorem formation_then_decay_transfer {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (hN0 : 0 < N0) (hne : ESIPT.Γ p ≠ p.k_T) :
    (∀ t : ℝ, 0 < t →
      0 < EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) ∧
    Tendsto (fun t : ℝ =>
        EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) atTop (𝓝 0) ∧
    ∀ᶠ t : ℝ in atTop,
      kfM * EXCIMERKIN.monomerPopulation N0 kM kfM t -
        kD * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t < 0 := by
  have hrt := ESIPT.tautomerPop_formation_then_decay p N0 hN0 hne
  have hEv := ESIPT.tautomerPop_eventually_deriv_neg p N0 hN0 hne
  have hfun : (fun t : ℝ =>
        EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) =
      (fun t : ℝ => ESIPT.tautomerPop p N0 t) :=
    funext (excimerPopulationNondeg_eq_tautomerPop h N0)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [excimerPopulationNondeg_eq_tautomerPop h N0 t]
    exact hrt.2.1 t ht
  · rw [hfun]
    exact hrt.2.2.1
  · have hEq : ∀ t : ℝ,
        kfM * EXCIMERKIN.monomerPopulation N0 kM kfM t -
          kD * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t =
        p.k_PT * ESIPT.normalPop p N0 t -
          p.k_T * ESIPT.tautomerPop p N0 t := by
      intro t
      rw [monomerPopulation_eq_normalPop h N0 t,
        excimerPopulationNondeg_eq_tautomerPop h N0 t, h.2.1, h.2.2]
    filter_upwards [hEv] with t ht
    rw [hEq t]
    exact ht

/-- Unique-maximum transfer: under `Γ p ≠ k_T` and `0 < N0`, the left
theorem `EXCIMERKIN.excimer_unique_maximum` transfers to the right tautomer
trajectory: the peak time is strictly positive, `ESIPT.tautomerPop p N0` has
a unique global maximum there, and its derivative vanishes there.

唯一极大值迁移：在 `Γ p ≠ k_T` 且 `0 < N0` 下，左定理
`EXCIMERKIN.excimer_unique_maximum` 迁移到右互变异构形轨迹：极大值时刻严格
为正，`ESIPT.tautomerPop p N0` 在该处取得唯一全局最大值且导数为零。 -/
theorem unique_maximum_transfer {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (hN0 : 0 < N0) (hne : ESIPT.Γ p ≠ p.k_T) :
    0 < EXCIMERKIN.excimerPeakTime kM kfM kD ∧
    EXCIMERKIN.HasUniqueMaximum (ESIPT.tautomerPop p N0)
      (EXCIMERKIN.excimerPeakTime kM kfM kD) ∧
    HasDerivAt (ESIPT.tautomerPop p N0) 0
      (EXCIMERKIN.excimerPeakTime kM kfM kD) := by
  have hΓne : EXCIMERKIN.gamma kM kfM ≠ kD := by
    intro heq
    apply hne
    rw [← gamma_eq h, ← h.2.2]
    exact heq
  have hkM : 0 < kM := by rw [h.1]; exact p.hN
  have hkf : 0 < kfM := by rw [h.2.1]; exact p.hPT
  have hkD : 0 < kD := by rw [h.2.2]; exact p.hT
  have hleft :=
    EXCIMERKIN.excimer_unique_maximum N0 kM kfM kD hN0 hkM hkf hkD hΓne
  have hfun : EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD =
      ESIPT.tautomerPop p N0 :=
    funext (excimerPopulationNondeg_eq_tautomerPop h N0)
  refine ⟨hleft.1, ?_, ?_⟩
  · rw [← hfun]
    exact hleft.2.1
  · rw [← hfun]
    exact hleft.2.2

/-- Integrated-yield transfer: the right theorem
`ESIPT.integrated_branch_yield` transfers to the left monomer flux:
`(∫_{t>0} kfM * monomerPopulation) / N0 = formationYield kM kfM`.

积分产率迁移：右定理 `ESIPT.integrated_branch_yield` 迁移到左单体通量：
`(∫_{t>0} kfM * monomerPopulation) / N0 = formationYield kM kfM`。 -/
theorem integrated_flux_transfer {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (hN0 : 0 < N0) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        kfM * EXCIMERKIN.monomerPopulation N0 kM kfM t) / N0 =
      formationYield kM kfM := by
  have hfun : (fun t : ℝ =>
        kfM * EXCIMERKIN.monomerPopulation N0 kM kfM t) =
      (fun t : ℝ => p.k_PT * ESIPT.normalPop p N0 t) := by
    funext t
    rw [monomerPopulation_eq_normalPop h N0 t, h.2.1]
  rw [hfun, ESIPT.integrated_branch_yield p N0 hN0,
    formationYield_eq_branchYield h]

/-- Emitted-photon-count transfer: the right theorem
`ESIPT.photonCount_integral` transfers to the left nondegenerate terminal
trajectory: for `0 ≤ k_r ≤ p.k_T` and `Γ p ≠ k_T`,
`∫_{t>0} k_r * excimerPopulationNondeg = ESIPT.photonCount p N0 k_r`.

发射光子数迁移：右定理 `ESIPT.photonCount_integral` 迁移到左非简并末端轨迹：
对 `0 ≤ k_r ≤ p.k_T` 且 `Γ p ≠ k_T`，
`∫_{t>0} k_r * excimerPopulationNondeg = ESIPT.photonCount p N0 k_r`。 -/
theorem photon_count_transfer {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD)
    (hne : ESIPT.Γ p ≠ p.k_T) (k_r : ℝ) (hk_r_nonneg : 0 ≤ k_r)
    (hk_r_le : k_r ≤ p.k_T) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
        k_r * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) =
      ESIPT.photonCount p N0 k_r := by
  have hfun : (fun t : ℝ =>
        k_r * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) =
      (fun t : ℝ => k_r * ESIPT.tautomerPop p N0 t) := by
    funext t
    rw [excimerPopulationNondeg_eq_tautomerPop h N0 t]
  rw [hfun]
  exact ESIPT.photonCount_integral p N0 k_r hk_r_nonneg hk_r_le hne

/-- Isotope-style comparison transfer: the right theorem
`ESIPT.isotope_branchYield` transfers to the left branch yield
`formationYield kM · = · / (kM + ·)`.  For positive `kM`, `kD` and
`kfMD < kfMH`, one has `formationYield kM kfMD < formationYield kM kfMH`.

同位素式比较迁移：把右定理 `ESIPT.isotope_branchYield` 迁移到左分支产率
`formationYield kM · = · / (kM + ·)`：对正的 `kM`、`kD` 且 `kfMD < kfMH`，
有 `formationYield kM kfMD < formationYield kM kfMH`。 -/
theorem isotope_formationYield {kM kfMD kfMH kD : ℝ}
    (hkM : 0 < kM) (hkD : 0 < kD) (hkfD : 0 < kfMD)
    (hlt : kfMD < kfMH) :
    formationYield kM kfMD < formationYield kM kfMH := by
  let pD : ESIPT.Params :=
    { k_N := kM, k_PT := kfMD, k_T := kD, hN := hkM, hPT := hkfD, hT := hkD }
  let pH : ESIPT.Params :=
    { k_N := kM, k_PT := kfMH, k_T := kD, hN := hkM,
      hPT := lt_trans hkfD hlt, hT := hkD }
  have h := ESIPT.isotope_branchYield pD pH (by rfl) (by rfl) hlt
  simpa [formationYield, ESIPT.branchYield, ESIPT.Γ, EXCIMERKIN.gamma, pD, pH]
    using h

/-- Degenerate-branch translation: under the bridge, the left degenerate
trajectory at `Γ = k_D` is `N0 * p.k_PT * (t * exp(-(Γ p * t)))` in the
right parameter language.  The right formalization itself states only the
nondegenerate branch `Γ ≠ k_T` (assumption A6) and has no degenerate
tautomer formula; this lemma exhibits the exact form the right model would
take at degeneracy.

简并分支翻译：在桥下，左工件在 `Γ = k_D` 的简并轨迹用右参数语言表示为
`N0 * p.k_PT * (t * exp(-(Γ p * t)))`。右工件本身只陈述非简并分支
`Γ ≠ k_T`（假设 A6），没有简并互变异构形公式；本引理给出右模型在简并点的
精确形式。 -/
theorem degenerate_branch_form {p : ESIPT.Params}
    {kM kfM kD N0 : ℝ} (h : bridgePremise p kM kfM kD) (t : ℝ) :
    EXCIMERKIN.excimerPopulationDeg N0 kfM (EXCIMERKIN.gamma kM kfM) t =
      N0 * p.k_PT * (t * Real.exp (-(ESIPT.Γ p * t))) := by
  unfold EXCIMERKIN.excimerPopulationDeg
  rw [gamma_eq h, h.2.1]

/-- **Main relation theorem.**  Under the explicit bridge premise
`bridgePremise p kM kfM kD` and `0 < N0`, the two accepted formalizations are
model-equivalent on the irreversible two-state network and their principal
results transfer as packaged in `ResultStatement`.

**主关系定理。** 在显式桥前提 `bridgePremise p kM kfM kD` 与 `0 < N0` 下，
两张已接受形式化在不可逆两态网络上模型内等价，其主要结果按
`ResultStatement` 所打包的方式互相迁移。 -/
theorem result (p : ESIPT.Params) (kM kfM kD N0 : ℝ)
    (hbridge : bridgePremise p kM kfM kD) (hN0 : 0 < N0) :
    ResultStatement p kM kfM kD N0 := by
  have hkD : 0 < kD := by rw [hbridge.2.2]; exact p.hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gamma_eq hbridge
  · exact formationYield_eq_branchYield hbridge
  · exact monomerPopulation_eq_normalPop hbridge N0
  · exact excimerPopulationNondeg_eq_tautomerPop hbridge N0
  · intro NM ND
    exact isExcimerSolution_iff_rightSolution hbridge NM ND
  · intro hne NM ND hSol
    exact right_solution_unique hbridge hne NM ND hSol
  · intro hne
    exact right_solution_exists hbridge hN0 hne
  · intro hne
    exact delayed_onset_transfer hbridge hN0 hne
  · intro hne
    exact formation_then_decay_transfer hbridge hN0 hne
  · intro hne
    exact unique_maximum_transfer hbridge hN0 hne
  · intro hne
    exact ⟨integrated_flux_transfer hbridge hN0,
      fun k_r hk0 hkle => photon_count_transfer hbridge hne k_r hk0 hkle⟩
  · intro kfMD kfMH hkM hkfD hlt
    exact isotope_formationYield hkM hkD hkfD hlt
  · intro _hΓ t
    exact degenerate_branch_form hbridge t

end ChemRelation
