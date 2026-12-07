import ChemLean.Kernel.Thermo
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EQUIL
open ChemLean.Kernel

noncomputable def quotient {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (a : ι → Set.Ioi (0 : ℝ)) : ReactionQuotient where
  Q := ∏ i, (a i : ℝ) ^ r.coeff i
  Q_pos := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (a i).property _

noncomputable def reactionG {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (μ : ι → ℝ) : ℝ := ∑ i, r.coeff i * μ i

theorem log_quotient {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (a : ι → Set.Ioi (0 : ℝ)) :
    Real.log (quotient r a).Q = ∑ i, r.coeff i * Real.log (a i : ℝ) := by
  unfold quotient
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (a i).property (r.coeff i)).ne')]
  simp only [Real.log_rpow (a _).property]

end EQUIL
