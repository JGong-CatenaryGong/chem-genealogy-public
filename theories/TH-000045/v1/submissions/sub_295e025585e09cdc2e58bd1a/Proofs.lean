/-
  Proofs.lean -- modular algebraic lemmas for TH-000045.
-/
import Mathlib
import Definitions
import Statements

set_option maxHeartbeats 0

noncomputable section

namespace BET

/-- Clearing denominators turns the linearized BET relation into the
    polynomial identity, and conversely. -/
theorem betLinearized_iff_betCleared
    (P V P0 Vm C : ℝ)
    (hV : V ≠ 0) (hP0 : P0 ≠ 0) (hdiff : P0 - P ≠ 0)
    (hVm : Vm ≠ 0) (hC : C ≠ 0) :
    betLinearized P V P0 Vm C ↔ betCleared P V P0 Vm C := by
  have hVmC : Vm * C ≠ 0 := mul_ne_zero hVm hC
  unfold betLinearized betCleared
  constructor
  · intro h
    field_simp [hV, hdiff, hVmC, hP0] at h
    ring_nf at h ⊢
    nlinarith [h]
  · intro h
    field_simp [hV, hdiff, hVmC, hP0]
    ring_nf at h ⊢
    nlinarith [h]

/-- Solving for V: the cleared form is equivalent to the explicit volume. -/
theorem betCleared_iff_betVolume
    (P V P0 Vm C : ℝ)
    (hdiff : P0 - P ≠ 0) (hden : P0 + (C - 1) * P ≠ 0) :
    betCleared P V P0 Vm C ↔ V = betVolume P P0 Vm C := by
  have hprod : (P0 - P) * (P0 + (C - 1) * P) ≠ 0 := mul_ne_zero hdiff hden
  unfold betCleared betVolume
  constructor
  · intro h
    field_simp [hprod]
    ring_nf at h ⊢
    nlinarith [h]
  · intro h
    field_simp [hprod] at h
    ring_nf at h ⊢
    nlinarith [h]

/-- Non-vacuity witness: P = 1, V = 4, P0 = 2, Vm = 3, C = 2. -/
theorem bet_admissible_nonempty : NontrivialityStatement := by
  refine ⟨1, 4, 2, 3, 2, ?_⟩
  norm_num [betLinearized, betVolume]

/-- Nonemptiness check for the ambient scalar type. -/
theorem bet_scalar_nontrivial : Nontrivial ℝ := inferInstance

end BET
