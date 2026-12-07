import Definitions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

namespace MLJ

theorem convergent_channels {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β Λ Δ ℏ ε Z W : ℝ) (E₀ : I → ℝ) (E₁ : J → ℝ) (ψ₀ : I → H) (ψ₁ : J → H)
    (hZpos : 0 < Z) (hZ : HasSum (fun i => Real.exp (-β * E₀ i)) Z)
    (hW : HasSum (fun p : I × J => Real.exp (-β * E₀ p.1) *
      overlapSq (ψ₀ p.1) (ψ₁ p.2) * profile β Λ ε (E₀ p.1) (E₁ p.2)) W) :
    let population := fun i => Real.exp (-β * E₀ i) / Z
    let channel := fun p : I × J => prefactor β Λ Δ ℏ * population p.1 *
      overlapSq (ψ₀ p.1) (ψ₁ p.2) * profile β Λ ε (E₀ p.1) (E₁ p.2)
    HasSum population 1 ∧ (∑' i, population i) = 1 ∧
      HasSum channel (prefactor β Λ Δ ℏ / Z * W) ∧
      (∑' p, channel p) = prefactor β Λ Δ ℏ / Z * W := by
  dsimp only
  have hn := hZ.div_const Z
  rw [div_self hZpos.ne'] at hn
  have hrate := hW.mul_left (prefactor β Λ Δ ℏ / Z)
  have heq (p : I × J) : (prefactor β Λ Δ ℏ / Z) *
      (Real.exp (-β * E₀ p.1) * overlapSq (ψ₀ p.1) (ψ₁ p.2) *
        profile β Λ ε (E₀ p.1) (E₁ p.2)) =
      prefactor β Λ Δ ℏ * (Real.exp (-β * E₀ p.1) / Z) *
        overlapSq (ψ₀ p.1) (ψ₁ p.2) * profile β Λ ε (E₀ p.1) (E₁ p.2) := by ring
  simp_rw [heq] at hrate
  exact ⟨hn, hn.tsum_eq, hrate, hrate.tsum_eq⟩

end MLJ
