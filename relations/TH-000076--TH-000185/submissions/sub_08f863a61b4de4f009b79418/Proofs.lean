/-
Proof layer and audit trail for the TH-000076 ↔ TH-000185 relation package
(`ChemRelation`).

`Statements.lean` already carries the proofs of the individual relation
claims; this module adds non-vacuity corollaries and the projections of
`ChemRelation.Result` that the submission is checked against.

* `nonempty_witness` — the concrete numerical witness at `D_e = 1/2` and
  `D_e = 2` is inhabited (`3/8 ≠ 7/8`).
* `result_left_uninhabited` — projection: the left configuration class is empty.
* `result_no_identification` — projection: bridge `BR-ID` is excluded.
* `result_morse_deriv` — projection: the Morse ground-level derivative.
* the `#print axioms` lines list the logical dependencies of the main
  declarations; only the three standard principles are expected.
-/
import Statements

namespace ChemRelation

open ChemLean.Theory.HellmannFeynman

noncomputable section

/-- Non-vacuity of the concrete witness: the two Morse values at `D_e = 1/2`
and `D_e = 2` differ (`3/8 ≠ 7/8`). -/
theorem nonempty_witness :
    MorseGroundCurve (1 / 2) = 3 / 8 ∧
    MorseGroundCurve 2 = 7 / 8 ∧
    MorseGroundCurve (1 / 2) ≠ MorseGroundCurve 2 :=
  ⟨witness.1, witness.2.1, witness.2.2.1⟩

/-- Projection of `ChemRelation.Result`: the left configuration class is empty. -/
theorem result_left_uninhabited {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : HellmannFeynmanConfiguration H) : False :=
  Result.left_uninhabited M

/-- Projection of `ChemRelation.Result`: bridge `BR-ID` is excluded. -/
theorem result_no_identification {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) :
    ¬ ∃ M : HellmannFeynmanConfiguration H, IdentifiesMorseGroundCurve M n (1 / 2) :=
  Result.no_identification n

/-- Projection of `ChemRelation.Result`: derivative of the Morse ground-level
curve at `D_e = 1/2`. -/
theorem result_morse_deriv : HasDerivAt MorseGroundCurve (1 / 2) (1 / 2) :=
  Result.morse_curve_deriv

end

end ChemRelation

#print axioms ChemRelation.left_config_uninhabited
#print axioms ChemRelation.morseGroundCurve_deriv
#print axioms ChemRelation.no_hf_morse_identification
#print axioms ChemRelation.witness
#print axioms ChemRelation.Result
