import Definitions

namespace EHT
open ChemLean.Kernel
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]

theorem secular_iff_matrix (H S : Matrix a a ℂ) (C : Matrix a b ℂ)
    (E : b → Quantity Dimension.energy) :
    (∀ μ i, ∑ ν, (H μ ν - (E i).val * S μ ν) * C ν i = 0) ↔
      H * C = S * C * Matrix.diagonal (fun i => ((E i).val : ℂ)) := by
  have entry (μ : a) (i : b) :
      (∑ ν, (H μ ν - (E i).val * S μ ν) * C ν i) =
        (H * C) μ i - ((S * C) * Matrix.diagonal (fun j => ((E j).val : ℂ))) μ i := by
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ν _
    ring
  constructor
  · intro h
    apply Matrix.ext
    intro μ i
    exact sub_eq_zero.mp ((entry μ i).symm.trans (h μ i))
  · intro h μ i
    rw [entry, h, sub_self]

end EHT
