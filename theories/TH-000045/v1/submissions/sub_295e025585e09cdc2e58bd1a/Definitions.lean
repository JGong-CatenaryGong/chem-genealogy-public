/-
  TH-000045 -- BET Adsorption Isotherm
  Definitions.lean -- Lean 4.17.0 / mathlib v4.17.0

  Scope discipline.  The Theory Card supplies no premises and no assumptions;
  the reported BET relation is therefore encoded as a relation (a Prop), not
  asserted as an unconditional law of nature.  The only side conditions used
  in the proofs are nonzero-denominator conditions needed for the displayed
  fractions to be defined.  They are well-definedness conditions on the
  algebraic expression, not physical bridge premises.
-/
import Mathlib

set_option maxHeartbeats 0

noncomputable section

namespace BET

/-- Relative pressure x = P / P0, with P0 the saturation vapour pressure. -/
def relativePressure (P P0 : ℝ) : ℝ := P / P0

/-- The fitting window alluded to by the Chinese statement ("在相对压力范围内").
    It is defined but deliberately NOT imposed on the main theorem: the card
    records no such premise. -/
def InRelativePressureRange (P P0 : ℝ) : Prop := 0 < P ∧ P < P0

/-- The linearized BET relation, verbatim from the Theory Card:
    `P / (V * (P0 - P)) = 1 / (Vm * C) + (C - 1) / (Vm * C) * (P / P0)`.
    Here V is the adsorbed amount, P0 the saturation vapour pressure,
    Vm the monolayer capacity and C the BET constant. -/
def betLinearized (P V P0 Vm C : ℝ) : Prop :=
  P / (V * (P0 - P)) = 1 / (Vm * C) + (C - 1) / (Vm * C) * (P / P0)

/-- The denominator-cleared form of `betLinearized`. -/
def betCleared (P V P0 Vm C : ℝ) : Prop :=
  P * Vm * C * P0 = V * (P0 - P) * (P0 + (C - 1) * P)

/-- The explicit BET volume obtained by solving the linearized relation for V. -/
def betVolume (P P0 Vm C : ℝ) : ℝ :=
  Vm * C * P * P0 / ((P0 - P) * (P0 + (C - 1) * P))

end BET
