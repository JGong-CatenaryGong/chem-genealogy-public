/-
  TH-000118 — Kirchhoff Temperature Laws for Reaction Enthalpy and Entropy
  Proofs module.

  This module proves:

  * the reaction-level differential laws, obtained from the per-species laws by
    linearity of the derivative over the finite stoichiometric sum;
  * the two integrated Kirchhoff laws, by the fundamental theorem of calculus;
  * the explicit-increment integrated laws in the presence of one first-order
    phase transition, reusing `ChemLean.Kernel.PhaseTransition`;
  * the gap and no-globally-smooth-surrogate theorems: a globally differentiable
    function with the same derivative cannot reproduce both endpoint enthalpies
    (resp. entropies) when the transition increment is nonzero.

  理论卡 TH-000118 —— 反应焓与反应熵的 Kirchhoff 温度定律，证明模块。

  本模块证明：

  * 反应级微分定律：由逐物种定律经有限化学计量和的导数线性性得到；
  * 两个积分 Kirchhoff 定律：由微积分基本定理得到；
  * 存在一个一级相变时的显式增量积分定律，复用
    `ChemLean.Kernel.PhaseTransition`；
  * 缺口定理与“无全局光滑替代”定理：当相变增量非零时，具有同一导数且全局
    可微的函数不可能同时重现两个端点的焓（或熵）。
-/
import Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Kirchhoff

variable {ι : Type*} [Fintype ι]

/-! ## Differential Kirchhoff laws -/

/-- Reaction-level enthalpy derivative: if every species satisfies
    `(∂H_i/∂T)_p = Cp_i` at `T`, then
    `(∂ΔrH°/∂T)_p = ∑ i, ν i * Cp_i = ΔrCp°` at `T`. -/
theorem hasDerivAt_reactionEnthalpy
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp H : ι → ℝ → ℝ) {T : ℝ}
    (h : ∀ i, HasDerivAt (H i) (Cp i T) T) :
    HasDerivAt (reactionEnthalpy σ H) (reactionHeatCapacity σ Cp T) T := by
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (A := fun i T => σ.coeff i * H i T) (A' := fun i => σ.coeff i * Cp i T)
    (fun i _ => HasDerivAt.const_mul (σ.coeff i) (h i))
  convert hsum using 1
  · ext T
    simp [reactionEnthalpy, Finset.sum_apply]
  · simp [reactionHeatCapacity]

/-- Reaction-level entropy derivative: if every species satisfies
    `(∂S_i/∂T)_p = Cp_i / T` at `T`, then
    `(∂ΔrS°/∂T)_p = (∑ i, ν i * Cp_i) / T = ΔrCp° / T` at `T`. -/
theorem hasDerivAt_reactionEntropy
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp Sf : ι → ℝ → ℝ) {T : ℝ}
    (h : ∀ i, HasDerivAt (Sf i) (Cp i T / T) T) :
    HasDerivAt (reactionEntropy σ Sf) (reactionHeatCapacity σ Cp T / T) T := by
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (A := fun i T => σ.coeff i * Sf i T) (A' := fun i => σ.coeff i * (Cp i T / T))
    (fun i _ => HasDerivAt.const_mul (σ.coeff i) (h i))
  convert hsum using 1
  · ext T
    simp [reactionEntropy, Finset.sum_apply]
  · rw [reactionHeatCapacity, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_div_assoc]

/-! ## Integrated Kirchhoff laws -/

/-- Integrated enthalpy law:
    `ΔrH°(T₂) - ΔrH°(T₁) = ∫_{T₁}^{T₂} ΔrCp°(T) dT`. -/
theorem kirchhoff_enthalpy_integral
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp H : ι → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hCp : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc a b))
    (hH : ∀ T, 0 < T → ∀ i, HasDerivAt (H i) (Cp i T) T) :
    (∫ T in a..b, reactionHeatCapacity σ Cp T)
      = reactionEnthalpy σ H b - reactionEnthalpy σ H a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro T hT
    have hT' : T ∈ Set.Icc a b := by
      simpa [Set.uIcc_of_le hab] using hT
    exact hasDerivAt_reactionEnthalpy σ Cp H (hH T (lt_of_lt_of_le ha hT'.1))
  · exact ContinuousOn.intervalIntegrable_of_Icc hab hCp

/-- Integrated entropy law:
    `ΔrS°(T₂) - ΔrS°(T₁) = ∫_{T₁}^{T₂} ΔrCp°(T)/T dT`. -/
theorem kirchhoff_entropy_integral
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp Sf : ι → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hCp : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a b))
    (hS : ∀ T, 0 < T → ∀ i, HasDerivAt (Sf i) (Cp i T / T) T) :
    (∫ T in a..b, reactionHeatCapacity σ Cp T / T)
      = reactionEntropy σ Sf b - reactionEntropy σ Sf a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro T hT
    have hT' : T ∈ Set.Icc a b := by
      simpa [Set.uIcc_of_le hab] using hT
    exact hasDerivAt_reactionEntropy σ Cp Sf (hS T (lt_of_lt_of_le ha hT'.1))
  · exact ContinuousOn.intervalIntegrable_of_Icc hab hCp

/-! ## Phase transitions: explicit increments -/

/-- The kernel's first-order transition entropy is the transition enthalpy
    divided by the transition temperature. -/
theorem PhaseTransition.deltaS_eq_deltaH_div (tr : ChemLean.Kernel.PhaseTransition) :
    tr.deltaS = tr.deltaH / tr.Ttr :=
  tr.equilibrium_relation

/-- Integrated enthalpy law across one explicit first-order phase transition:
    the transition enthalpy `tr.deltaH` appears as a separate term and is not
    absorbed into a single smooth heat-capacity integral. -/
theorem phaseTransition_enthalpy_integral
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (H₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn H₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn H₀ (Set.Icc tr.Ttr b))
    (hcpL : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc a tr.Ttr))
    (hcpR : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc tr.Ttr b))
    (hH : ∀ T, 0 < T → T ≠ tr.Ttr → HasDerivAt H₀ (reactionHeatCapacity σ Cp T) T) :
    transitionEnthalpy H₀ tr b - transitionEnthalpy H₀ tr a
      = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T)
        + tr.deltaH
        + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T) := by
  have hleft : (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T)
      = H₀ tr.Ttr - H₀ a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcontL ?_ ?_
    · intro T hT
      exact hH T (lt_trans ha0 hT.1) hT.2.ne
    · exact ContinuousOn.intervalIntegrable_of_Icc ha.le hcpL
  have hright : (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T)
      = H₀ b - H₀ tr.Ttr := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hcontR ?_ ?_
    · intro T hT
      exact hH T (lt_trans tr.Ttr_pos hT.1) hT.1.ne'
    · exact ContinuousOn.intervalIntegrable_of_Icc hb.le hcpR
  have hstep : transitionEnthalpy H₀ tr b - transitionEnthalpy H₀ tr a
      = (H₀ b - H₀ a) + tr.deltaH := by
    have hnot : ¬ tr.Ttr ≤ a := not_le.mpr ha
    simp [transitionEnthalpy, hnot, hb.le]
    ring
  have hbase : H₀ b - H₀ a
      = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T)
        + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T) := by
    rw [hleft, hright]
    ring
  rw [hstep, hbase]
  ring

/-- Integrated entropy law across one explicit first-order phase transition:
    the transition entropy `tr.deltaS` appears as a separate term. -/
theorem phaseTransition_entropy_integral
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (S₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn S₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn S₀ (Set.Icc tr.Ttr b))
    (hcpL : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a tr.Ttr))
    (hcpR : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc tr.Ttr b))
    (hS : ∀ T, 0 < T → T ≠ tr.Ttr →
      HasDerivAt S₀ (reactionHeatCapacity σ Cp T / T) T) :
    transitionEntropy S₀ tr b - transitionEntropy S₀ tr a
      = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
        + tr.deltaS
        + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T) := by
  have hleft : (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
      = S₀ tr.Ttr - S₀ a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcontL ?_ ?_
    · intro T hT
      exact hS T (lt_trans ha0 hT.1) hT.2.ne
    · exact ContinuousOn.intervalIntegrable_of_Icc ha.le hcpL
  have hright : (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T)
      = S₀ b - S₀ tr.Ttr := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hcontR ?_ ?_
    · intro T hT
      exact hS T (lt_trans tr.Ttr_pos hT.1) hT.1.ne'
    · exact ContinuousOn.intervalIntegrable_of_Icc hb.le hcpR
  have hstep : transitionEntropy S₀ tr b - transitionEntropy S₀ tr a
      = (S₀ b - S₀ a) + tr.deltaS := by
    have hnot : ¬ tr.Ttr ≤ a := not_le.mpr ha
    simp [transitionEntropy, hnot, hb.le]
    ring
  have hbase : S₀ b - S₀ a
      = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
        + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T) := by
    rw [hleft, hright]
    ring
  rw [hstep, hbase]
  ring

/-- The transition entropy term written through the kernel equilibrium relation
    `ΔS_tr = ΔH_tr / T_tr`. -/
theorem phaseTransition_entropy_integral_deltaH
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (S₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn S₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn S₀ (Set.Icc tr.Ttr b))
    (hcpL : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a tr.Ttr))
    (hcpR : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc tr.Ttr b))
    (hS : ∀ T, 0 < T → T ≠ tr.Ttr →
      HasDerivAt S₀ (reactionHeatCapacity σ Cp T / T) T) :
    transitionEntropy S₀ tr b - transitionEntropy S₀ tr a
      = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
        + tr.deltaH / tr.Ttr
        + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T) := by
  rw [phaseTransition_entropy_integral σ Cp S₀ tr ha0 ha hb hcontL hcontR hcpL hcpR hS,
    PhaseTransition.deltaS_eq_deltaH_div]

/-! ## The transition increment is not captured by a smooth surrogate -/

/-- Across a nonzero transition the endpoint enthalpy difference differs from the
    integral of `ΔrCp°` over the whole interval by exactly `tr.deltaH`; in
    particular a single smooth heat-capacity integral misses the transition. -/
theorem transition_enthalpy_gap
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (H₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn H₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn H₀ (Set.Icc tr.Ttr b))
    (hcp : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc a b))
    (hH : ∀ T, 0 < T → T ≠ tr.Ttr → HasDerivAt H₀ (reactionHeatCapacity σ Cp T) T)
    (htr : tr.deltaH ≠ 0) :
    transitionEnthalpy H₀ tr b - transitionEnthalpy H₀ tr a
      ≠ ∫ T in a..b, reactionHeatCapacity σ Cp T := by
  intro heq
  have hphase := phaseTransition_enthalpy_integral σ Cp H₀ tr ha0 ha hb
    hcontL hcontR
    (hcp.mono (Set.Icc_subset_Icc le_rfl hb.le))
    (hcp.mono (Set.Icc_subset_Icc ha.le le_rfl)) hH
  have hsplit : (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T)
      + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T)
      = ∫ T in a..b, reactionHeatCapacity σ Cp T := by
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc ha.le
        (hcp.mono (Set.Icc_subset_Icc le_rfl hb.le))
    · exact ContinuousOn.intervalIntegrable_of_Icc hb.le
        (hcp.mono (Set.Icc_subset_Icc ha.le le_rfl))
  have hphase' : transitionEnthalpy H₀ tr b - transitionEnthalpy H₀ tr a
      = (∫ T in a..b, reactionHeatCapacity σ Cp T) + tr.deltaH := by
    calc transitionEnthalpy H₀ tr b - transitionEnthalpy H₀ tr a
        = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T)
          + tr.deltaH
          + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T) := hphase
      _ = ((∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T)
          + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T)) + tr.deltaH := by ring
      _ = (∫ T in a..b, reactionHeatCapacity σ Cp T) + tr.deltaH := by rw [hsplit]
  rw [heq] at hphase'
  have hzero : tr.deltaH = 0 := by linarith
  exact htr hzero

/-- Entropic analogue of `transition_enthalpy_gap`. -/
theorem transition_entropy_gap
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (S₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn S₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn S₀ (Set.Icc tr.Ttr b))
    (hcp : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a b))
    (hS : ∀ T, 0 < T → T ≠ tr.Ttr →
      HasDerivAt S₀ (reactionHeatCapacity σ Cp T / T) T)
    (htr : tr.deltaS ≠ 0) :
    transitionEntropy S₀ tr b - transitionEntropy S₀ tr a
      ≠ ∫ T in a..b, reactionHeatCapacity σ Cp T / T := by
  intro heq
  have hphase := phaseTransition_entropy_integral σ Cp S₀ tr ha0 ha hb
    hcontL hcontR
    (hcp.mono (Set.Icc_subset_Icc le_rfl hb.le))
    (hcp.mono (Set.Icc_subset_Icc ha.le le_rfl)) hS
  have hsplit : (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
      + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T)
      = ∫ T in a..b, reactionHeatCapacity σ Cp T / T := by
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact ContinuousOn.intervalIntegrable_of_Icc ha.le
        (hcp.mono (Set.Icc_subset_Icc le_rfl hb.le))
    · exact ContinuousOn.intervalIntegrable_of_Icc hb.le
        (hcp.mono (Set.Icc_subset_Icc ha.le le_rfl))
  have hphase' : transitionEntropy S₀ tr b - transitionEntropy S₀ tr a
      = (∫ T in a..b, reactionHeatCapacity σ Cp T / T) + tr.deltaS := by
    calc transitionEntropy S₀ tr b - transitionEntropy S₀ tr a
        = (∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
          + tr.deltaS
          + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T) := hphase
      _ = ((∫ T in a..tr.Ttr, reactionHeatCapacity σ Cp T / T)
          + (∫ T in tr.Ttr..b, reactionHeatCapacity σ Cp T / T)) + tr.deltaS := by ring
      _ = (∫ T in a..b, reactionHeatCapacity σ Cp T / T) + tr.deltaS := by rw [hsplit]
  rw [heq] at hphase'
  have hzero : tr.deltaS = 0 := by linarith
  exact htr hzero

/-- No globally differentiable function whose derivative is the reaction heat
    capacity can reproduce both endpoint enthalpies when the phase transition
    increment is nonzero: one smooth heat-capacity function is not enough. -/
theorem no_globally_smooth_enthalpy
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (H₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn H₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn H₀ (Set.Icc tr.Ttr b))
    (hcp : ContinuousOn (reactionHeatCapacity σ Cp) (Set.Icc a b))
    (hH : ∀ T, 0 < T → T ≠ tr.Ttr → HasDerivAt H₀ (reactionHeatCapacity σ Cp T) T)
    (htr : tr.deltaH ≠ 0) :
    ¬ ∃ F : ℝ → ℝ,
        (∀ T, HasDerivAt F (reactionHeatCapacity σ Cp T) T) ∧
        F a = transitionEnthalpy H₀ tr a ∧
        F b = transitionEnthalpy H₀ tr b := by
  rintro ⟨F, hF, hFa, hFb⟩
  have hFTC : (∫ T in a..b, reactionHeatCapacity σ Cp T) = F b - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro T _
      exact hF T
    · exact ContinuousOn.intervalIntegrable_of_Icc (le_trans ha.le hb.le) hcp
  rw [hFa, hFb] at hFTC
  exact transition_enthalpy_gap σ Cp H₀ tr ha0 ha hb hcontL hcontR hcp hH htr hFTC.symm

/-- No globally differentiable function whose derivative is `ΔrCp°/T` can
    reproduce both endpoint entropies when the phase transition entropy
    increment is nonzero. -/
theorem no_globally_smooth_entropy
    (σ : ChemLean.Kernel.ReactionStoichiometry ι) (Cp : ι → ℝ → ℝ) (S₀ : ℝ → ℝ)
    (tr : ChemLean.Kernel.PhaseTransition) {a b : ℝ}
    (ha0 : 0 < a) (ha : a < tr.Ttr) (hb : tr.Ttr < b)
    (hcontL : ContinuousOn S₀ (Set.Icc a tr.Ttr))
    (hcontR : ContinuousOn S₀ (Set.Icc tr.Ttr b))
    (hcp : ContinuousOn (fun T => reactionHeatCapacity σ Cp T / T) (Set.Icc a b))
    (hS : ∀ T, 0 < T → T ≠ tr.Ttr →
      HasDerivAt S₀ (reactionHeatCapacity σ Cp T / T) T)
    (htr : tr.deltaS ≠ 0) :
    ¬ ∃ F : ℝ → ℝ,
        (∀ T, HasDerivAt F (reactionHeatCapacity σ Cp T / T) T) ∧
        F a = transitionEntropy S₀ tr a ∧
        F b = transitionEntropy S₀ tr b := by
  rintro ⟨F, hF, hFa, hFb⟩
  have hFTC : (∫ T in a..b, reactionHeatCapacity σ Cp T / T) = F b - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro T _
      exact hF T
    · exact ContinuousOn.intervalIntegrable_of_Icc (le_trans ha.le hb.le) hcp
  rw [hFa, hFb] at hFTC
  exact transition_entropy_gap σ Cp S₀ tr ha0 ha hb hcontL hcontR hcp hS htr hFTC.symm

end Kirchhoff

/-! ## A concrete two-species model (non-vacuity data) -/

/-! Concrete two-species standard-state data used by the non-triviality checks:
    species `0` is a product with `ν = 1` and `Cp = 30`, species `1` is a
    reactant with `ν = -1` and `Cp = 20`, so `ΔrCp° = 10`. -/
namespace Kirchhoff.Demo

noncomputable def stoich : ChemLean.Kernel.ReactionStoichiometry (Fin 2) :=
  { coeff := fun i => if i = 0 then 1 else -1 }
noncomputable def Cp : Fin 2 → ℝ → ℝ := fun i _ => if i = 0 then 30 else 20
noncomputable def H : Fin 2 → ℝ → ℝ := fun i T => (if i = 0 then 30 else 20) * T
noncomputable def S : Fin 2 → ℝ → ℝ := fun i T => (if i = 0 then 30 else 20) * Real.log T

theorem cp_eq (T : ℝ) : reactionHeatCapacity stoich Cp T = 10 := by
  simp [reactionHeatCapacity, stoich, Cp, Fin.sum_univ_two]
  ring

theorem H_eq (T : ℝ) : reactionEnthalpy stoich H T = 10 * T := by
  simp [reactionEnthalpy, stoich, H, Fin.sum_univ_two]
  ring

theorem S_eq (T : ℝ) : reactionEntropy stoich S T = 10 * Real.log T := by
  simp [reactionEntropy, stoich, S, Fin.sum_univ_two]
  ring

theorem H_deriv : ∀ T, 0 < T → ∀ i, HasDerivAt (H i) (Cp i T) T := by
  intro T _ i
  fin_cases i
  · change HasDerivAt (fun T => (30 : ℝ) * T) 30 T
    simpa using (hasDerivAt_id T).const_mul (30 : ℝ)
  · change HasDerivAt (fun T => (20 : ℝ) * T) 20 T
    simpa using (hasDerivAt_id T).const_mul (20 : ℝ)

theorem S_deriv : ∀ T, 0 < T → ∀ i, HasDerivAt (S i) (Cp i T / T) T := by
  intro T hT i
  have hlog : HasDerivAt Real.log T⁻¹ T := Real.hasDerivAt_log hT.ne'
  fin_cases i
  · change HasDerivAt (fun T => (30 : ℝ) * Real.log T) (30 / T) T
    simpa [div_eq_mul_inv] using hlog.const_mul (30 : ℝ)
  · change HasDerivAt (fun T => (20 : ℝ) * Real.log T) (20 / T) T
    simpa [div_eq_mul_inv] using hlog.const_mul (20 : ℝ)

theorem cp_continuousOn (a b : ℝ) :
    ContinuousOn (reactionHeatCapacity stoich Cp) (Set.Icc a b) := by
  convert (continuousOn_const : ContinuousOn (fun _ : ℝ => (10 : ℝ)) (Set.Icc a b)) using 1
  funext T
  exact cp_eq T

theorem cpDiv_continuousOn (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun T => reactionHeatCapacity stoich Cp T / T) (Set.Icc a b) := by
  have hfun : (fun T => reactionHeatCapacity stoich Cp T / T) = fun T => (10 : ℝ) / T := by
    funext T
    rw [cp_eq]
  rw [hfun]
  refine continuousOn_const.div continuousOn_id ?_
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  exact hx0.ne'

/-- Concrete first-order transition at `Ttr = 350 K` with `ΔH_tr = 500 J/mol`
    and the kernel equilibrium relation `ΔS_tr = ΔH_tr / T_tr`. -/
noncomputable def tr : ChemLean.Kernel.PhaseTransition :=
  { Ttr := 350
    Ttr_pos := by norm_num
    deltaH := 500
    deltaS := 500 / 350
    equilibrium_relation := rfl }

end Kirchhoff.Demo
