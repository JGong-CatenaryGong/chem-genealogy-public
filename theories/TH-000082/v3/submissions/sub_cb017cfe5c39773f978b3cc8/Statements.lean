import Proofs.Secular

namespace EHT
open ChemLean.Kernel
theorem extended_huckel {a b V : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (χ : a → V)
    (I : a → Quantity Dimension.energy) (K : ℝ) (C : Matrix a b ℂ)
    (E : b → Quantity Dimension.energy) :
    let S := overlap χ
    let H := hamiltonian I K S
    (∀ μ, H μ μ = -((I μ).val : ℂ)) ∧
    (∀ μ ν, μ ≠ ν → H μ ν = (K / 2 : ℝ) * (H μ μ + H ν ν) * S μ ν) ∧
    ((∀ μ i, ∑ ν, (H μ ν - (E i).val * S μ ν) * C ν i = 0) ↔
      H * C = S * C * Matrix.diagonal (fun i => ((E i).val : ℂ))) := by
  dsimp only
  refine ⟨?_, ?_, secular_iff_matrix _ _ _ _⟩
  · intro μ
    simp [hamiltonian]
  · intro μ ν h
    simp [hamiltonian, h]

end EHT
