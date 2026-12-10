/-
  ChemLean — TH-000143 Structure-Factor Pair Cancellation and Systematic Absences.

  Theory module: the fractional-coordinate form `hu + kv + lw ∈ ℤ + 1/2` of the
  cancellation condition, its specialisation to body and face centring, and the final
  packaged statement of the two selection rules.
-/
import Statements

namespace StructureFactor

open Complex

/-- The general reciprocal-lattice phase `2π(h u + k v + l w)` at the body-centring
translation `(1/2,1/2,1/2)` equals the body-centring phase `π(h+k+l)`. -/
theorem blochPhase_body (h k l : ℤ) :
    blochPhase h k l (1 / 2) (1 / 2) (1 / 2) = bodyPhase h k l := by
  unfold blochPhase bodyPhase
  push_cast
  ring

/-- The reciprocal-lattice phase at the face-centring translation `(0,1/2,1/2)` equals
`π(k+l)`. -/
theorem blochPhase_faceA (h k l : ℤ) :
    blochPhase h k l 0 (1 / 2) (1 / 2) = facePhaseA h k l := by
  unfold blochPhase facePhaseA
  push_cast
  ring

/-- The fractional-coordinate cancellation condition: the pair amplitude vanishes exactly
when `h u + k v + l w` is half an odd integer, i.e. `2 (h u + k v + l w)` is an odd
integer. -/
theorem fractional_cancellation {f : ℝ} (hf : f ≠ 0) (h k l : ℤ) (u v w : ℝ) :
    pairAmplitude f (blochPhase h k l u v w) = 0 ↔
      ∃ m : ℤ, (h : ℝ) * u + (k : ℝ) * v + (l : ℝ) * w = (m : ℝ) + 1 / 2 := by
  rw [pairAmplitude_eq_zero_iff hf]
  constructor
  · rintro ⟨m, hm⟩
    unfold blochPhase at hm
    have h2 : (2 * ((h : ℝ) * u + (k : ℝ) * v + (l : ℝ) * w)) * Real.pi
        = (2 * (m : ℝ) + 1) * Real.pi := by
      rw [← hm]
      ring
    have hdiv : 2 * ((h : ℝ) * u + (k : ℝ) * v + (l : ℝ) * w) = 2 * (m : ℝ) + 1 :=
      mul_right_cancel₀ Real.pi_ne_zero h2
    refine ⟨m, ?_⟩
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    unfold blochPhase
    rw [hm]
    ring

/-- Packaged main result of the card. -/
theorem structure_factor_absences (f : ℝ) (hf : f ≠ 0) :
    (∀ h k l : ℤ, pairAmplitude f (bodyPhase h k l) = 0 ↔ Odd (h + k + l)) ∧
      (∀ h k l : ℤ, facePresent f h k l ↔
        ((Even h ∧ Even k ∧ Even l) ∨ (Odd h ∧ Odd k ∧ Odd l))) ∧
        pairAmplitude 1 Real.pi = 0 :=
  ⟨fun h k l => body_absence_iff hf h k l,
    fun h k l => face_present_iff hf h k l, witness_pair_zero⟩

end StructureFactor
