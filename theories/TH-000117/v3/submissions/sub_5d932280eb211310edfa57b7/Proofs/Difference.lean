import Definitions
import ChemLean.Kernel.Stoichiometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace GHelm
open ChemLean.Kernel

theorem reaction_difference {ι : Type*} [Fintype ι] (r : ReactionStoichiometry ι)
    (f : ι → ℝ → ℝ) (d e : ι → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hd : ∀ i, HasDerivAt (f i) (d i) t) (he : ∀ i, e i = f i t - t * d i) :
    let Δf := fun x => ∑ i, r.coeff i * f i x
    let Δe := ∑ i, r.coeff i * e i
    Δe = Δf t - t * deriv Δf t ∧
      HasDerivAt (fun x => Δf x / x) (-Δe / t ^ 2) t := by
  dsimp only
  have hsum : HasDerivAt (fun x => ∑ i, r.coeff i * f i x) (∑ i, r.coeff i * d i) t :=
    HasDerivAt.fun_sum fun i _ => (hd i).const_mul (r.coeff i)
  have henergy : (∑ i, r.coeff i * e i) =
      (∑ i, r.coeff i * f i t) - t * ∑ i, r.coeff i * d i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he i]
    ring
  exact ⟨by rw [hsum.deriv]; exact henergy, quotient_relation ht hsum henergy⟩

end GHelm
