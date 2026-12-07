import Definitions
import Proofs.Chain
import Proofs.Ring

namespace HMOSPEC

theorem huckel_spectra (n m : ℕ) (α β : ℝ) :
    (∀ j : Fin (n + 1), (chainOperator α β (n + 1)).HasEigenvector
      (chainEnergy α β j) (chainCoeff j) ∧ ∑ r, (chainCoeff j r) ^ 2 = 1) ∧
    Submodule.span ℝ (Set.range (chainCoeff (N := n + 1))) = ⊤ ∧
    (∀ k : ZMod (m + 3), (∀ r, ringHamiltonian α β (ringCoeff k) r =
      ringEnergy α β k * ringCoeff k r) ∧ (∑ r, ‖ringCoeff k r‖ ^ 2 = 1) ∧
      ringEnergy α β (-k) = ringEnergy α β k) ∧
    (∀ (v : ZMod (m + 3) → ℂ) r, ∑ k, ringCoeff k r *
      (∑ s, ringCoeff k (-s) * v s) = v r) := by
  exact ⟨fun j => ⟨chain_hasEigenvector α β j, chain_normalized j⟩, chain_spans _,
    fun k => ⟨ring_eigen α β k, ring_normalized k, ring_reflection α β k⟩, ring_complete⟩

theorem kernel_spectral_ranges (n m : ℕ) (α β : ℝ) :
    Set.range (finiteLadder (Nat.zero_lt_succ n) (chainEnergy α β)).energy =
      Set.range (chainEnergy (N := n + 1) α β) ∧
    Set.range (finiteLadder (show 0 < m + 3 by omega)
      (fun k => ringEnergy α β (ZMod.finEquiv (m + 3) k))).energy =
      Set.range (ringEnergy (N := m + 3) α β) := by
  refine ⟨ladder_range _ _, ?_⟩
  rw [ladder_range]
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(ZMod.finEquiv _).symm k, by simp⟩

theorem paired_modes_triangle (α β : ℝ) :
    (1 : ZMod 3) ≠ -1 ∧ ringEnergy α β (1 : ZMod 3) = ringEnergy α β (-1 : ZMod 3) := by
  exact ⟨by decide, (ring_reflection α β (1 : ZMod 3)).symm⟩

end HMOSPEC

