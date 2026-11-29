/-
  Statements.lean -- exact claims extracted from the Theory Card.

  Claims are encoded as Prop-valued definitions so that this module introduces
  no proof terms.  The proofs live in Proofs.lean and Theory.lean.
-/
import Mathlib
import Definitions

set_option maxHeartbeats 0

namespace BET

/-- Main claim.  The linearized BET relation stated in the card is equivalent
    to the explicit solved form, subject only to nonzero denominators. -/
def MainStatement : Prop :=
  ∀ (P V P0 Vm C : ℝ),
    V ≠ 0 →
    P0 ≠ 0 →
    P0 - P ≠ 0 →
    Vm ≠ 0 →
    C ≠ 0 →
    P0 + (C - 1) * P ≠ 0 →
    (betLinearized P V P0 Vm C ↔ V = betVolume P P0 Vm C)

/-- Non-vacuity (non-triviality) claim for the main statement. -/
def NontrivialityStatement : Prop :=
  ∃ (P V P0 Vm C : ℝ),
    V ≠ 0 ∧ P0 ≠ 0 ∧ P0 - P ≠ 0 ∧ Vm ≠ 0 ∧ C ≠ 0 ∧
    P0 + (C - 1) * P ≠ 0 ∧ betLinearized P V P0 Vm C ∧
    V = betVolume P P0 Vm C

/-- The denominator-cleared characterisation used in the proof. -/
def ClearedStatement : Prop :=
  ∀ (P V P0 Vm C : ℝ),
    V ≠ 0 → P0 ≠ 0 → P0 - P ≠ 0 → Vm ≠ 0 → C ≠ 0 →
    (betLinearized P V P0 Vm C ↔ betCleared P V P0 Vm C)

end BET
