/-
  TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  Statements module.

  This module states, in the orientation used by the theory card,

  * the two integrated Kirchhoff laws
    `ΔrH°(T₂) = ΔrH°(T₁) + ∫ ΔrCp° dT` and
    `ΔrS°(T₂) = ΔrS°(T₁) + ∫ ΔrCp°/T dT`;
  * a capstone theorem bundling the two differential laws and the two integrated
    laws;
  * the bundled `SpeciesData` interface and its unpacking theorems;
  * concrete two-species witnesses showing that the hypotheses are satisfiable
    and that the conclusions have numerical content (including the explicit
    phase-transition increment and the failure of a single globally smooth
    surrogate).

  理论卡 TH-000118 —— 反应焓与反应熵的 Kirchhoff 温度定律，陈述模块。

  本模块按理论卡的书写方向陈述：

  * 两个积分 Kirchhoff 定律
    `ΔrH°(T₂) = ΔrH°(T₁) + ∫ ΔrCp° dT` 与
    `ΔrS°(T₂) = ΔrS°(T₁) + ∫ ΔrCp°/T dT`；
  * 捆绑两个微分定律与两个积分定律的总定理；
  * 打包的 `SpeciesData` 接口及其解包定理；
  * 具体双物种见证，说明假设可满足、结论有数值内容（包括显式相变增量以及
    单一全局光滑替代函数的不存在性）。
-/
import Proofs

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Kirchhoff

variable {ι : Type*} [Fintype ι]

/-! ## The card's integrated forms -/

/-- Card orientation of the integrated enthalpy law:
    `ΔrH°(T₂) = ΔrH°(T₁) + ∫_{T₁}^{T₂} ΔrCp°(T) dT`. -/
theorem kirchhoff_enthalpy_transfer
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp H : ι → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hCp : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc a b))
    (hH : ∀ T, 0 < T → ∀ i, HasDerivAt (H i) (Cp i T) T) :
    reactionEnthalpy σ H b
      = reactionEnthalpy σ H a + ∫ T in a..b, reactionHeatCapacity σ Cp T := by
  rw [kirchhoff_enthalpy_integral σ Cp H ha hab hCp hH]
  ring

/-- Card orientation of the integrated entropy law:
    `ΔrS°(T₂) = ΔrS°(T₁) + ∫_{T₁}^{T₂} ΔrCp°(T)/T dT`. -/
theorem kirchhoff_entropy_transfer
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp Sf : ι → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hCp : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a b))
    (hS : ∀ T, 0 < T → ∀ i, HasDerivAt (Sf i) (Cp i T / T) T) :
    reactionEntropy σ Sf b
      = reactionEntropy σ Sf a + ∫ T in a..b, reactionHeatCapacity σ Cp T / T := by
  rw [kirchhoff_entropy_integral σ Cp Sf ha hab hCp hS]
  ring

/-- Capstone theorem: the two differential Kirchhoff laws and the two integrated
    Kirchhoff laws, all under one set of species-level hypotheses. -/
theorem kirchhoff_temperature_laws
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp H Sf : ι → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hCp : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc a b))
    (hCpT : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a b))
    (hH : ∀ T, 0 < T → ∀ i, HasDerivAt (H i) (Cp i T) T)
    (hS : ∀ T, 0 < T → ∀ i, HasDerivAt (Sf i) (Cp i T / T) T) :
    (∀ T, 0 < T →
        HasDerivAt (reactionEnthalpy σ H) (reactionHeatCapacity σ Cp T) T) ∧
    (∀ T, 0 < T →
        HasDerivAt (reactionEntropy σ Sf) (reactionHeatCapacity σ Cp T / T) T) ∧
    ((∫ T in a..b, reactionHeatCapacity σ Cp T)
      = reactionEnthalpy σ H b - reactionEnthalpy σ H a) ∧
    ((∫ T in a..b, reactionHeatCapacity σ Cp T / T)
      = reactionEntropy σ Sf b - reactionEntropy σ Sf a) := by
  exact ⟨fun T hT => hasDerivAt_reactionEnthalpy σ Cp H (hH T hT),
    fun T hT => hasDerivAt_reactionEntropy σ Cp Sf (hS T hT),
    kirchhoff_enthalpy_integral σ Cp H ha hab hCp hH,
    kirchhoff_entropy_integral σ Cp Sf ha hab hCpT hS⟩

/-! ## Bundled interface -/

/-- Bundled reaction-level enthalpy derivative law, unpacked from the structure
    field `SpeciesData.H_deriv`. -/
theorem SpeciesData.hasDerivAt_enthalpy (M : SpeciesData ι) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (reactionEnthalpy M.stoich M.H) (reactionHeatCapacity M.stoich M.Cp T) T :=
  hasDerivAt_reactionEnthalpy M.stoich M.Cp M.H (M.H_deriv T hT)

/-- Bundled reaction-level entropy derivative law, unpacked from the structure
    field `SpeciesData.S_deriv`. -/
theorem SpeciesData.hasDerivAt_entropy (M : SpeciesData ι) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (reactionEntropy M.stoich M.S) (reactionHeatCapacity M.stoich M.Cp T / T) T :=
  hasDerivAt_reactionEntropy M.stoich M.Cp M.S (M.S_deriv T hT)

/-- Bundled capstone theorem for a `SpeciesData` record; the regularity
    hypotheses remain explicit, and the derivative laws are supplied by the
    structure projections. -/
theorem SpeciesData.kirchhoff_temperature_laws (M : SpeciesData ι) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hCp : ContinuousOn (reactionHeatCapacity M.stoich M.Cp) (Set.Icc a b))
    (hCpT : ContinuousOn (fun T => reactionHeatCapacity M.stoich M.Cp T / T) (Set.Icc a b)) :
    (∀ T, 0 < T →
        HasDerivAt (reactionEnthalpy M.stoich M.H) (reactionHeatCapacity M.stoich M.Cp T) T) ∧
    (∀ T, 0 < T →
        HasDerivAt (reactionEntropy M.stoich M.S) (reactionHeatCapacity M.stoich M.Cp T / T) T) ∧
    ((∫ T in a..b, reactionHeatCapacity M.stoich M.Cp T)
      = reactionEnthalpy M.stoich M.H b - reactionEnthalpy M.stoich M.H a) ∧
    ((∫ T in a..b, reactionHeatCapacity M.stoich M.Cp T / T)
      = reactionEntropy M.stoich M.S b - reactionEntropy M.stoich M.S a) :=
  Kirchhoff.kirchhoff_temperature_laws M.stoich M.Cp M.H M.S ha hab hCp hCpT
    M.H_deriv M.S_deriv

/-! ## Non-vacuity and non-triviality witnesses -/

namespace Demo

theorem Hcont (a b : ℝ) :
    ContinuousOn (fun T : ℝ => (10 : ℝ) * T) (Set.Icc a b) :=
  (continuous_const.mul continuous_id).continuousOn.mono (Set.subset_univ _)

theorem Scont (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun T : ℝ => (10 : ℝ) * Real.log T) (Set.Icc a b) := by
  refine continuousOn_const.mul ?_
  exact Real.continuousOn_log.mono (fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hx.1])

theorem Hbase_deriv (T : ℝ) (_hT : 0 < T) :
    HasDerivAt (fun T : ℝ => (10 : ℝ) * T) 10 T := by
  simpa using (hasDerivAt_id T).const_mul (10 : ℝ)

theorem Sbase_deriv (T : ℝ) (hT : 0 < T) :
    HasDerivAt (fun T : ℝ => (10 : ℝ) * Real.log T) (10 / T) T := by
  simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hT.ne').const_mul (10 : ℝ)

/-- At `300 K` the reaction enthalpy derivative equals `10 J/(mol·K)`. -/
theorem nontriviality_enthalpy_derivative :
    HasDerivAt (reactionEnthalpy stoich H) 10 300 := by
  have h := hasDerivAt_reactionEnthalpy stoich Cp H (T := 300)
    (fun i => H_deriv 300 (by norm_num) i)
  rwa [cp_eq] at h

/-- At `300 K` the reaction entropy derivative equals `10 / 300 = 1 / 30`. -/
theorem nontriviality_entropy_derivative :
    HasDerivAt (reactionEntropy stoich S) (1 / 30) 300 := by
  have h := hasDerivAt_reactionEntropy stoich Cp S (T := 300)
    (fun i => S_deriv 300 (by norm_num) i)
  rw [cp_eq] at h
  convert h using 1
  norm_num

/-- The integrated enthalpy law evaluates to `1000 J/mol` on the concrete model
    over `300 K → 400 K`. -/
theorem nontriviality_enthalpy_integral :
    (∫ T in (300 : ℝ)..400, reactionHeatCapacity stoich Cp T) = 1000 := by
  rw [kirchhoff_enthalpy_integral stoich Cp H (by norm_num) (by norm_num)
    (cp_continuousOn 300 400) H_deriv]
  rw [H_eq, H_eq]
  ring

/-- The integrated entropy law evaluates to `10 log 400 - 10 log 300` on the
    concrete model over `300 K → 400 K`, a nonzero value. -/
theorem nontriviality_entropy_integral :
    (∫ T in (300 : ℝ)..400, reactionHeatCapacity stoich Cp T / T)
      = 10 * Real.log 400 - 10 * Real.log 300 := by
  rw [kirchhoff_entropy_integral stoich Cp S (by norm_num) (by norm_num)
    (cpDiv_continuousOn 300 400 (by norm_num)) S_deriv]
  rw [S_eq, S_eq]

/-- Across the explicit transition at `350 K`, the enthalpy formula gives
    `1000 + 500 = 1500 J/mol` over `300 K → 400 K`. -/
theorem nontriviality_transition_enthalpy :
    transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 400
      - transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 300 = 1500 := by
  have h := phaseTransition_enthalpy_integral stoich Cp (fun T : ℝ => (10 : ℝ) * T) tr
    (a := 300) (b := 400) (by norm_num [tr]) (by norm_num [tr]) (by norm_num [tr])
    (Hcont 300 350) (Hcont 350 400)
    (cp_continuousOn 300 350) (cp_continuousOn 350 400)
    (fun T hT _ => by
      rw [cp_eq]
      exact Hbase_deriv T hT)
  have h' : transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 400
      - transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 300
      = (∫ T in (300 : ℝ)..350, reactionHeatCapacity stoich Cp T)
        + 500
        + (∫ T in (350 : ℝ)..400, reactionHeatCapacity stoich Cp T) := by
    simpa [tr] using h
  rw [h']
  have h1 : (∫ T in (300 : ℝ)..350, reactionHeatCapacity stoich Cp T) = 500 := by
    rw [intervalIntegral.integral_congr (fun x _ => cp_eq x)]
    norm_num
  have h2 : (∫ T in (350 : ℝ)..400, reactionHeatCapacity stoich Cp T) = 500 := by
    rw [intervalIntegral.integral_congr (fun x _ => cp_eq x)]
    norm_num
  rw [h1, h2]
  norm_num

/-- The transition entropy formula with the kernel relation
    `ΔS_tr = ΔH_tr / T_tr` gives the explicit increment `500 / 350`. -/
theorem nontriviality_transition_entropy :
    transitionEntropy (fun T : ℝ => (10 : ℝ) * Real.log T) tr 400
      - transitionEntropy (fun T : ℝ => (10 : ℝ) * Real.log T) tr 300
      = (∫ T in (300 : ℝ)..350, reactionHeatCapacity stoich Cp T / T)
        + 500 / 350
        + (∫ T in (350 : ℝ)..400, reactionHeatCapacity stoich Cp T / T) := by
  have h := phaseTransition_entropy_integral_deltaH stoich Cp
    (fun T : ℝ => (10 : ℝ) * Real.log T) tr
    (a := 300) (b := 400) (by norm_num [tr]) (by norm_num [tr]) (by norm_num [tr])
    (Scont 300 350 (by norm_num)) (Scont 350 400 (by norm_num))
    (cpDiv_continuousOn 300 350 (by norm_num))
    (cpDiv_continuousOn 350 400 (by norm_num))
    (fun T hT _ => by
      rw [cp_eq]
      exact Sbase_deriv T hT)
  have h' : transitionEntropy (fun T : ℝ => (10 : ℝ) * Real.log T) tr 400
      - transitionEntropy (fun T : ℝ => (10 : ℝ) * Real.log T) tr 300
      = (∫ T in (300 : ℝ)..350, reactionHeatCapacity stoich Cp T / T)
        + 500 / 350
        + (∫ T in (350 : ℝ)..400, reactionHeatCapacity stoich Cp T / T) := by
    simpa [tr] using h
  exact h' 

/-- The smooth enthalpy integral over `300 K → 400 K` is `1000 J/mol`, which
    differs by `500 J/mol` from the transition-corrected endpoint difference. -/
theorem nontriviality_transition_gap :
    transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 400
      - transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 300
      ≠ ∫ T in (300 : ℝ)..400, reactionHeatCapacity stoich Cp T := by
  rw [nontriviality_transition_enthalpy, nontriviality_enthalpy_integral]
  norm_num

/-- Instantiation of the card-orientation enthalpy transfer law on the concrete
    model over `300 K → 400 K`. -/
theorem nontriviality_transfer :
    reactionEnthalpy stoich H 400
      = reactionEnthalpy stoich H 300
        + ∫ T in (300 : ℝ)..400, reactionHeatCapacity stoich Cp T := by
  rw [Kirchhoff.kirchhoff_enthalpy_transfer stoich Cp H (by norm_num) (by norm_num)
    (cp_continuousOn 300 400) H_deriv]

/-- The capstone theorem instantiated on the concrete model: both integrated
    laws hold simultaneously, with the enthalpy integral equal to `1000 J/mol`
    and the entropy integral equal to `10 log 400 - 10 log 300`. -/
theorem nontriviality_temperature_laws :
    (∫ T in (300 : ℝ)..400, reactionHeatCapacity stoich Cp T) = 1000
      ∧ (∫ T in (300 : ℝ)..400, reactionHeatCapacity stoich Cp T / T)
        = 10 * Real.log 400 - 10 * Real.log 300 := by
  have h := Kirchhoff.kirchhoff_temperature_laws stoich Cp H S (a := 300) (b := 400)
    (by norm_num) (by norm_num) (cp_continuousOn 300 400)
    (cpDiv_continuousOn 300 400 (by norm_num)) H_deriv S_deriv
  refine ⟨?_, ?_⟩
  · rw [h.2.2.1, H_eq, H_eq]
    ring
  · rw [h.2.2.2, S_eq, S_eq]

/-- No globally differentiable function with derivative `ΔrCp°` reproduces both
    endpoint enthalpies of the transition model: one smooth heat-capacity
    function is insufficient. -/
theorem nontriviality_no_smooth :
    ¬ ∃ F : ℝ → ℝ,
        (∀ T, HasDerivAt F (reactionHeatCapacity stoich Cp T) T) ∧
        F 300 = transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 300 ∧
        F 400 = transitionEnthalpy (fun T : ℝ => (10 : ℝ) * T) tr 400 := by
  apply no_globally_smooth_enthalpy stoich Cp (fun T : ℝ => (10 : ℝ) * T) tr
    (a := 300) (b := 400) (by norm_num [tr]) (by norm_num [tr]) (by norm_num [tr])
    (Hcont 300 350) (Hcont 350 400)
    (cp_continuousOn 300 400)
    (fun T hT _ => by
      rw [cp_eq]
      exact Hbase_deriv T hT)
    (by norm_num : (500 : ℝ) ≠ 0)

end Demo

end Kirchhoff
