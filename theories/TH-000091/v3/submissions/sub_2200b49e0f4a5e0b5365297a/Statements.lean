import Proofs

/-!
# Rabi oscillations: bundled statement of the card
-/

set_option maxHeartbeats 800000

namespace RABI

/-- Bundled content of the theory card: the rotating-frame eigenvalues are `±Ω_R/2`,
the maximal transfer is bounded by one, the excited-state probability oscillates with
period `2π/Ω_R`, and at exact resonance complete inversion is reached at `Ω t = π`. -/
def Result (Delta Omega : ℝ) : Prop :=
  (∀ lam, (rabiMatrix Delta Omega - lam • 1).det = 0 →
      lam = generalizedRabiFrequency Delta Omega / 2 ∨
        lam = -(generalizedRabiFrequency Delta Omega / 2)) ∧
  (0 < Delta ^ 2 + Omega ^ 2 → transferAmplitude Delta Omega ≤ 1) ∧
  (generalizedRabiFrequency Delta Omega ≠ 0 → ∀ t,
      excitedProbability Delta Omega (t + 2 * Real.pi / generalizedRabiFrequency Delta Omega) =
        excitedProbability Delta Omega t) ∧
  (0 < Omega → excitedProbability 0 Omega (Real.pi / Omega) = 1)

/-- The bundled statement holds for every detuning and Rabi frequency. -/
theorem Result_proof (Delta Omega : ℝ) : Result Delta Omega := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam h
    exact eigenvalue_iff h
  · intro h
    exact transferAmplitude_le_one h
  · intro hg t
    exact period hg
  · intro hO
    exact resonant_peak hO

end RABI
