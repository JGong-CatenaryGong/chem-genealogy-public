import Proofs.Alternation

namespace SD

theorem slater_properties {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X) :
    (wave χ x = ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) *
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ j, χ j (x (σ j))) ∧
    (∀ i j : Fin N, i ≠ j → wave χ (x ∘ Equiv.swap i j) = -wave χ x) ∧
    (∀ i j : Fin N, i ≠ j → χ i = χ j → wave χ x = 0) :=
  ⟨expansion χ x, exchange χ x, exclusion χ x⟩

end SD
