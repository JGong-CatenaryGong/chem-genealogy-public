import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Einstein detailed balance × Herzberg–Teller dark-state activation: proofs

Proofs of the two bridge-premise candidates and of the boundary observations:

* `ChemRelation.templateInstance_proved` — bridge premise B1 holds for every
  Condon-dark model and zero-mean environment, by the right theory's
  `HTVIB.meanRate_eq_variance`.
* `ChemRelation.template_absorptionCoefficient_eq_meanRate` — under the same
  substitution the left theory's absorption coefficient equals the right
  theory's ensemble mean radiative rate.
* `ChemRelation.not_sharedPrefactor` — bridge premise B2 is refuted: the right
  model with `b = 0` has `C ‖b‖² = 0`, while `g2 / g1 = 1` for `g1 = g2 = 1`.
* `ChemRelation.boundary_left_fails_right_holds` — the left detailed-balance
  predicate fails on `(2, 1, 1, 1)` while the right witness model and two-point
  environment satisfy the ensemble identity with value `1`; the two interfaces
  are therefore not tied by a definitional or result equivalence.
-/

namespace ChemRelation

open MeasureTheory

/-- **Bridge premise B1 (discharged).**  The right theory's ensemble identity
`⟨k_r⟩ = C ‖b‖² σ²` is an instance of the left theory's detailed-balance
predicate under `g1 := 1`, `g2 := C ‖b‖²`, `B12 := ⟨k_r⟩`, `B21 := σ²`. -/
theorem templateInstance_proved : bridgePremise_templateInstance := by
  intro M Γ hmu hmean
  unfold Einstein.detailedBalance
  rw [one_mul]
  exact HTVIB.meanRate_eq_variance M hmu Γ hmean

/-- Under the template substitution, the left theory's absorption coefficient
`(g2 / g1) * B21` equals the right theory's ensemble mean radiative rate. -/
theorem template_absorptionCoefficient_eq_meanRate
    (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment) (hmu : M.mu0 = 0)
    (hmean : Γ.mean = 0) :
    Einstein.absorptionCoefficient 1 (M.C * ‖M.b‖ ^ 2) Γ.variance =
      ∫ q, M.radiativeRate q ∂Γ.μ := by
  have hb := Einstein.absorptionCoefficient_eq_iff
    (g1 := 1) (g2 := M.C * ‖M.b‖ ^ 2)
    (B12 := ∫ q, M.radiativeRate q ∂Γ.μ) (B21 := Γ.variance)
    (by norm_num : (1 : ℝ) ≠ 0)
  exact hb.mpr (templateInstance_proved M Γ hmu hmean)

/-- **Bridge premise B2 (excluded).**  The candidate identification of the left
degeneracy ratio `g2 / g1` with the right rate prefactor `C ‖b‖²` is false:
`zeroDerivativeModel` has `b = 0`, hence `C ‖b‖² = 0`, while `g2 / g1 = 1` for
`g1 = g2 = 1`. -/
theorem not_sharedPrefactor : ¬ bridgePremise_sharedPrefactor := by
  intro h
  have h1 := h zeroDerivativeModel 1 1 (by norm_num) (by norm_num)
  have h2 : zeroDerivativeModel.C * ‖zeroDerivativeModel.b‖ ^ 2 = 0 := by
    simp [zeroDerivativeModel]
  rw [h2] at h1
  norm_num at h1

/-- Boundary observation: the left detailed-balance predicate fails on
`(2, 1, 1, 1)` while the right witness model and its two-point environment give
the ensemble rate `1`.  Hence no definitional or result equivalence links the
two interfaces. -/
theorem boundary_left_fails_right_holds :
    ¬ Einstein.detailedBalance 2 1 1 1 ∧
      ∫ q, HTVIB.witnessModel.radiativeRate q ∂HTVIB.twoPointEnv.μ = 1 :=
  ⟨Einstein.nontriviality_counterexample.2, HTVIB.witness_meanRate_twoPoint⟩

end ChemRelation
