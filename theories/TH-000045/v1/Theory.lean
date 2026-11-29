/-
  Theory.lean -- entry point for TH-000045 (BET Adsorption Isotherm).
  Lean 4.17.0 / mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace BET

/-- Main theorem.  Under the nonzero-denominator side conditions, the
    linearized BET relation from the Theory Card is equivalent to the explicit
    solved form for the adsorbed amount V. -/
theorem betLinearized_iff_betVolume
    (P V P0 Vm C : ℝ)
    (hV : V ≠ 0) (hP0 : P0 ≠ 0) (hdiff : P0 - P ≠ 0)
    (hVm : Vm ≠ 0) (hC : C ≠ 0)
    (hden : P0 + (C - 1) * P ≠ 0) :
    betLinearized P V P0 Vm C ↔ V = betVolume P P0 Vm C := by
  exact (betLinearized_iff_betCleared P V P0 Vm C hV hP0 hdiff hVm hC).trans
    (betCleared_iff_betVolume P V P0 Vm C hdiff hden)

/-- The packaged claim stated in Statements.lean holds. -/
theorem mainStatement : MainStatement := by
  intro P V P0 Vm C hV hP0 hdiff hVm hC hden
  exact betLinearized_iff_betVolume P V P0 Vm C hV hP0 hdiff hVm hC hden

/-- The denominator-cleared claim stated in Statements.lean holds. -/
theorem clearedStatement : ClearedStatement := by
  intro P V P0 Vm C hV hP0 hdiff hVm hC
  exact betLinearized_iff_betCleared P V P0 Vm C hV hP0 hdiff hVm hC

/-- Final packaged result: main claim plus its non-vacuity witness. -/
theorem theory_TH_000045 : MainStatement ∧ NontrivialityStatement :=
  ⟨mainStatement, bet_admissible_nonempty⟩

end BET
