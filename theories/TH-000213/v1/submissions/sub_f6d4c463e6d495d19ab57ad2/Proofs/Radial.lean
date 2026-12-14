/-
  General radial consequences of the Coulomb singular balance.
  Coulomb 奇异平衡的一般径向推论。
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace ChemLean.KATO

/-- Solve the singular balance for the radial derivative. -/
theorem radialDerivative_eq (c : CoulombRadialChannel) :
    deriv c.radialProfile 0 =
      (c.reducedMass * c.coulombCharge * c.radialProfile 0) /
        ((c.angularMomentum : ℝ) + 1) := by
  have hden : ((c.angularMomentum : ℝ) + 1) ≠ 0 := by
    have hnonneg : (0 : ℝ) ≤ (c.angularMomentum : ℝ) := Nat.cast_nonneg _
    linarith
  apply (eq_div_iff hden).2
  calc
    deriv c.radialProfile 0 * ((c.angularMomentum : ℝ) + 1) =
        ((c.angularMomentum : ℝ) + 1) * deriv c.radialProfile 0 := by ring
    _ = c.reducedMass * c.coulombCharge * c.radialProfile 0 := c.singular_balance

/-- At a node the cusp relation forces zero projected radial derivative. -/
theorem radialDerivative_eq_zero_of_value_eq_zero (c : CoulombRadialChannel)
    (hnode : c.radialProfile 0 = 0) : deriv c.radialProfile 0 = 0 := by
  rw [radialDerivative_eq, hnode]
  ring

/--
A differentiable even radial profile has zero derivative at coalescence.
This is the local mathematical reason a smooth Gaussian-only radial expansion
has zero nuclear cusp derivative; it is not an assertion about exact Coulombic
wavefunctions.
-/
theorem smooth_even_radial_derivative_zero (f : ℝ → ℝ)
    (hdiff : DifferentiableAt ℝ f 0) (heven : ∀ r, f (-r) = f r) :
    deriv f 0 = 0 := by
  have hneg : HasDerivAt (fun r : ℝ => -r) (-1) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).neg using 1
    · ext r
      rfl
  have hcomp : HasDerivAt (fun r => f (-r)) (-deriv f 0) 0 := by
    convert HasDerivAt.comp (𝕜 := ℝ) (𝕜' := ℝ) 0 hdiff.hasDerivAt hneg using 1 <;>
      simp [Function.comp_def]
  have hfun : (fun r => f (-r)) = f := funext heven
  rw [hfun] at hcomp
  have hunique := hcomp.unique hdiff.hasDerivAt
  linarith

end ChemLean.KATO
