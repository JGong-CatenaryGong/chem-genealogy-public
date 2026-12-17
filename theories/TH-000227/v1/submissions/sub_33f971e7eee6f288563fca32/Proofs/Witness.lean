import Proofs.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Non-degeneracy and separation witness

A concrete linear adiabatic-connection model with `U[ρ] = 1` and
`⟨Ψ_λ | V_ee | Ψ_λ⟩ = 3 + 2λ`.  It satisfies the density-fixed ground-state
path fields of `AdiabaticConnectionPath`, has `E_x = 2`, `E_xc = 3`, and
`E_c = 1`, so the correlation integral is strictly nonzero and differs from the
full exchange–correlation integral.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Concrete linear adiabatic path: state and coupling coordinate coincide,
`ee` expectation is `3 + 2λ`, external potential cancels the state-dependent
part of the coupling energy, and the Hartree energy is `1`. -/
def linearWitness : AdiabaticConnectionPath where
  State := ℝ
  Density := Unit
  densityOf := fun _ => ()
  admissible := fun _ => True
  kineticExpectation := fun _ => 0
  eeInteractionExpectation := fun ψ => 3 + 2 * ψ
  externalPotential := fun lam ψ => -(2 * lam * ψ)
  referenceDensity := ()
  groundState := fun lam => lam
  groundState_admissible := by
    intro lam _hlam
    trivial
  density_fixed := by
    intro lam _hlam
    rfl
  groundState_minimizes := by
    intro lam _hlam ψ _hψ
    have hEq :
        (0 : ℝ) + lam * (3 + 2 * lam) + -(2 * lam * lam) =
          (0 : ℝ) + lam * (3 + 2 * ψ) + -(2 * lam * ψ) := by
      ring
    exact le_of_eq hEq
  hartreeEnergy := 1
  integrability_W := by
    show IntervalIntegrable (fun lam : ℝ => (3 + 2 * lam) - 1) volume 0 1
    have hcont : Continuous (fun lam : ℝ => (3 + 2 * lam) - 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const
    exact hcont.intervalIntegrable 0 1

/-- The witness has exact exchange–correlation integral `E_xc = 3`. -/
theorem linearWitness_xcEnergy : xcEnergy linearWitness = 3 := by
  unfold xcEnergy
  have hfun :
      (fun lam : ℝ => W linearWitness lam) = fun lam : ℝ => 2 + 2 * lam := by
    funext lam
    simp only [W, couplingEE, linearWitness]
    ring
  rw [hfun]
  have hconst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hlin : IntervalIntegrable (fun lam : ℝ => 2 * lam) volume 0 1 := by
    have hcont : Continuous (fun lam : ℝ => 2 * lam) :=
      continuous_const.mul continuous_id
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hconst hlin]
  rw [intervalIntegral.integral_const_mul]
  norm_num [integral_id]

/-- The witness has exact exchange `E_x = W_0 = 2`. -/
theorem linearWitness_exactExchange : exactExchange linearWitness = 2 := by
  simp [exactExchange, W, couplingEE, linearWitness]
  norm_num

/-- The witness has nonzero correlation energy `E_c = 1`. -/
theorem linearWitness_correlationEnergy : correlationEnergy linearWitness = 1 := by
  unfold correlationEnergy
  rw [linearWitness_xcEnergy, linearWitness_exactExchange]
  norm_num

/-- The witness exact exchange is nonzero. -/
theorem linearWitness_exactExchange_ne_zero : exactExchange linearWitness ≠ 0 := by
  rw [linearWitness_exactExchange]
  norm_num

/-- The witness separates the full exchange–correlation integral from the
correlation integral. -/
theorem linearWitness_xcEnergy_ne_correlationEnergy :
    xcEnergy linearWitness ≠ correlationEnergy linearWitness := by
  rw [linearWitness_xcEnergy, linearWitness_correlationEnergy]
  norm_num

/-- Bundled nontriviality check for the witness. -/
theorem linearWitness_values :
    xcEnergy linearWitness = 3 ∧
      exactExchange linearWitness = 2 ∧
      correlationEnergy linearWitness = 1 ∧
      0 < correlationEnergy linearWitness ∧
      xcEnergy linearWitness ≠ correlationEnergy linearWitness := by
  refine ⟨linearWitness_xcEnergy, linearWitness_exactExchange,
    linearWitness_correlationEnergy, ?_, linearWitness_xcEnergy_ne_correlationEnergy⟩
  rw [linearWitness_correlationEnergy]
  norm_num

end

end ChemLean.ACHYB
