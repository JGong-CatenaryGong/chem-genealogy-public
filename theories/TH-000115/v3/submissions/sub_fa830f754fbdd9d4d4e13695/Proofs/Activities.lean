import Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EQUIL
open ChemLean.Kernel

noncomputable def scaledActivity (correction level standard : Set.Ioi (0 : ℝ)) :
    Set.Ioi (0 : ℝ) :=
  ⟨(correction : ℝ) * ((level : ℝ) / (standard : ℝ)),
    (show 0 < (correction : ℝ) * ((level : ℝ) / (standard : ℝ)) from mul_pos correction.2 (div_pos level.2 standard.2))⟩

theorem corrected_quotient {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (g y s : ι → Set.Ioi (0 : ℝ)) :
    (quotient r (fun i => scaledActivity (g i) (y i) (s i))).Q =
      (quotient r g).Q * ∏ i, ((y i : ℝ) / (s i : ℝ)) ^ r.coeff i := by
  unfold quotient
  dsimp only [scaledActivity]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Real.mul_rpow (le_of_lt (g i).property)
    (div_nonneg (le_of_lt (y i).property) (le_of_lt (s i).property))

theorem ideal_quotient {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (y s : ι → Set.Ioi (0 : ℝ)) :
    let one : Set.Ioi (0 : ℝ) := ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩
    (quotient r (fun i => scaledActivity one (y i) (s i))).Q =
      (∏ i, ((y i : ℝ) / (s i : ℝ)) ^ r.coeff i) ∧
    (quotient r (fun i => scaledActivity one (y i) one)).Q =
      ∏ i, (y i : ℝ) ^ r.coeff i := by
  simp [quotient, scaledActivity]

end EQUIL
