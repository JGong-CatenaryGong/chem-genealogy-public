import Proofs.Alternation
import ChemLean.Kernel.Symmetry
import Mathlib.GroupTheory.GroupAction.DomAct.Basic

namespace SD

theorem density_invariant {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) :
    ChemLean.Kernel.IsInvariantObservable (G := (Equiv.Perm (Fin N))ᵈᵐᵃ)
      (fun x : Fin N → X => Complex.normSq (wave χ x)) := by
  intro g x
  let σ : Equiv.Perm (Fin N) := DomMulAct.mk.symm g
  change Complex.normSq (wave χ (x ∘ σ)) = Complex.normSq (wave χ x)
  rw [permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end SD
