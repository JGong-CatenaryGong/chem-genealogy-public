import Proofs.Eightfold

namespace ERISYM

open MeasureTheory

private theorem twoPointIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂(Measure.dirac 0 + Measure.dirac 1) = f 0 + f 1 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem distinctIntegralWitness :
    ∃ (μ : Measure ℝ) (χ : Bool → ℝ → ℝ),
      (∀ q, Integrable (Function.uncurry (integrand χ q)) (μ.prod μ)) ∧
      eri μ χ ((false,false),(false,false)) = 0 ∧
      eri μ χ ((false,false),(true,true)) = 1 ∧
      Eightfold (eri μ χ) (false,false) (true,true) := by
  let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let χ : Bool → ℝ → ℝ := fun i x => if i then x else 1 - x
  have h (q : Quartet Bool) :
      Integrable (Function.uncurry (integrand χ q)) (μ.prod μ) := by
    simp only [μ, Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac,
      integrable_add_measure]
    exact ⟨⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩,
      ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩⟩
  refine ⟨μ, χ, h, ?_, ?_, eightfold μ χ _ _ (h _)⟩ <;>
    simp [eri, μ, twoPointIntegral, integrand, χ, Real.dist_eq]

end ERISYM
