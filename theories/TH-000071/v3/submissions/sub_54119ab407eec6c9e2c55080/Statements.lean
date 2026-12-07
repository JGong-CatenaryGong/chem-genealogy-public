import Definitions
import Proofs.EDensity
import Proofs.ECoulomb

noncomputable section
open MeasureTheory
namespace EDEN

open Filter
open scoped Topology

theorem fixed_state_coulomb {ρ : Point → ℝ} (Z : ℝ) (R v : Point)
    (f : ℝ → ℝ) (c : ℝ) (hρ : Measurable ρ) (s : Set ℝ) (hs : s ∈ 𝓝 0)
    (bound : Point → ℝ) (henergy : Integrable (attractionIntegrand ρ Z R v 0))
    (hlip : ∀ᵐ r, LipschitzOnWith (Real.nnabs (bound r))
      (fun t => attractionIntegrand ρ Z R v t r) s) (hbound : Integrable bound)
    (hform : f =ᶠ[𝓝 0] fun t => c + ∫ r, attractionIntegrand ρ Z R v t r) :
    HasDerivAt f (electronicGradient ρ Z R v) 0 :=
  ((fixedDensity_hasDerivAt ρ Z R v hρ s hs bound henergy hlip hbound).const_add c).congr_of_eventuallyEq hform

theorem density_force_balance {Y V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (ν : Measure Y) [SFinite ν] (ψ : Point × Y → ℂ)
    (hL1 : Integrable (fun z => ‖ψ z‖ ^ 2) (volume.prod ν))
    (hunit : ∫ z, ‖ψ z‖ ^ 2 ∂volume.prod ν = 1)
    {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point) (a : Fin n) (v : Point)
    (energy : ℝ × V → ℝ) (state : ℝ → V) (velocity : V)
    (L : (ℝ × V) →L[ℝ] ℝ) (hEnergy : HasFDerivAt energy L (0, state 0))
    (hState : HasDerivAt state velocity 0) (hStationary : L (0, velocity) = 0)
    (hsep : ∀ b, b ≠ a → R a ≠ R b)
    (hweighted : Integrable (fun z : Point × Y => coulombDirection (R a - z.1) v * ‖ψ z‖ ^ 2)
      (volume.prod ν))
    (hfixed : HasDerivAt (fun t => energy (t, state 0))
      (electronicGradient (electronDensity N ν ψ) (Z a) (R a) v) 0) :
    let ρ := electronDensity N ν ψ
    let total := fun t => energy (t, state t) + nuclearEnergyPath Z R a v t
    (∫ r, ρ r) = (N : ℝ) ∧
    (-deriv total 0 = nuclearRepulsion Z R a v - electronicGradient ρ (Z a) (R a) v) ∧
    (deriv total 0 = 0 ↔ electronicGradient ρ (Z a) (R a) v = nuclearRepulsion Z R a v) ∧
    electronicGradient ρ (Z a) (R a) v =
      Z a * (N * ∫ z, coulombDirection (R a - z.1) v * ‖ψ z‖ ^ 2 ∂volume.prod ν) := by
  have hconstant := stationary_path energy (fun _ => state 0) 0 0 L
    hEnergy (hasDerivAt_const _ _) L.map_zero
  have hpath := stationary_path energy state 0 velocity L hEnergy hState hStationary
  rw [hconstant.unique hfixed] at hpath
  obtain ⟨_, hf, hb⟩ := force_and_balance _ Z R a v _ hsep hpath
  refine ⟨electronDensity_mass N volume ν ψ hL1 hunit, hf, hb, ?_⟩
  unfold electronicGradient
  congr 1
  simp_rw [mul_comm (electronDensity N ν ψ _)]
  exact
    (local_expectation N volume ν ψ (fun r => coulombDirection (R a - r) v) hweighted)

end EDEN



