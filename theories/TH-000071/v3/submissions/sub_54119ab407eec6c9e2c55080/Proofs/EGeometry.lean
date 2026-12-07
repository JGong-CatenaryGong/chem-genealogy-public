import Proofs.EForce

open MeasureTheory
noncomputable section
namespace EDEN

def balancedConfigurations {n : ℕ} (D : Set (Fin n → Point))
    (Z : Fin n → ℝ) (ρ : (Fin n → Point) → Point → ℝ) : Set (Fin n → Point) :=
  {R | R ∈ D ∧ ∀ a v, electronicGradient (ρ R) (Z a) (R a) v = nuclearRepulsion Z R a v}

theorem balancedConfigurations_congr_ae {n : ℕ} (D : Set (Fin n → Point))
    (Z : Fin n → ℝ) {ρ σ : (Fin n → Point) → Point → ℝ}
    (h : ∀ R ∈ D, ρ R =ᵐ[volume] σ R) :
    balancedConfigurations D Z ρ = balancedConfigurations D Z σ := by
  ext R
  constructor
  · rintro ⟨hD, hb⟩
    exact ⟨hD, fun a v => (electronicGradient_congr_ae (h R hD) _ _ _).symm.trans (hb a v)⟩
  · rintro ⟨hD, hb⟩
    exact ⟨hD, fun a v => (electronicGradient_congr_ae (h R hD) _ _ _).trans (hb a v)⟩

theorem balancedConfigurations_eq_stationary {n : ℕ} (D : Set (Fin n → Point))
    (Z : Fin n → ℝ) (ρ : (Fin n → Point) → Point → ℝ)
    (electronic : (Fin n → Point) → Fin n → Point → ℝ → ℝ)
    (hsep : ∀ R ∈ D, Function.Injective R)
    (he : ∀ R ∈ D, ∀ a v,
      HasDerivAt (electronic R a v) (electronicGradient (ρ R) (Z a) (R a) v) 0) :
    balancedConfigurations D Z ρ =
      {R ∈ D | ∀ a v, deriv (electronic R a v + nuclearEnergyPath Z R a v) 0 = 0} := by
  have hequiv (R : Fin n → Point) (hR : R ∈ D) (a : Fin n) (v : Point) :=
    (force_and_balance (ρ R) Z R a v (electronic R a v)
      (fun _ h => (hsep R hR).ne h.symm) (he R hR a v)).2.2
  ext R
  constructor
  · rintro ⟨hD, hb⟩
    exact ⟨hD, fun a v => (hequiv R hD a v).mpr (hb a v)⟩
  · rintro ⟨hD, hs⟩
    exact ⟨hD, fun a v => (hequiv R hD a v).mp (hs a v)⟩

end EDEN
