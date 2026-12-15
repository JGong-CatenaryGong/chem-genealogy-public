/-
Proof layer of the LZ ↔ HEN relation package (`ChemRelation`).

`Statements.lean` already carries the proofs of the individual relation claims;
this module adds the non-vacuity corollaries and the audit trail that the
submission is checked against.

* `nonempty_hydrogenicSweep` — the bridge construction is inhabited by concrete
  hydrogenic data, so `ChemRelation.Result` is not a vacuous statement.
* `result_exponent` / `result_exclusion` — the two relation-critical projections
  of `ChemRelation.Result`, restated for direct citation.
* the `#print axioms` lines list the logical dependencies of the main
  declarations; only the three standard principles are expected.
-/
import Statements

namespace ChemRelation

noncomputable section

/-- The bridge construction is inhabited: concrete hydrogenic data with a
nonvanishing bridge slope. -/
theorem nonempty_hydrogenicSweep : Nonempty HydrogenicSweep :=
  ⟨exampleSweep⟩

/-- The composed exponent, as a projection of the main declaration. -/
theorem result_exponent (S : HydrogenicSweep) :
    S.model.exponent =
      4 * Real.pi * S.V ^ 2 / (3 * S.hbar * (S.mu / S.me) * |S.Z0 * S.v| * S.ER) :=
  Result.exponent_composition S

/-- The exclusion point, as a projection of the main declaration. -/
theorem result_exclusion (mu me Z0 v ER : ℝ) (hmu : mu ≠ 0) (hme : me ≠ 0)
    (hER : ER ≠ 0) (h : Z0 ≠ 0 ∨ v ≠ 0) :
    ¬ ∃ a : ℝ, ∀ t : ℝ, rampedGap mu me Z0 v ER t = a * t :=
  Result.no_linear_normal_form mu me Z0 v ER hmu hme hER h

/-- The concrete witness, as a projection of the main declaration. -/
theorem result_witness :
    rampedGap 1 1 1 1 1 1 = 3 ∧ exampleSweep.model.exponent = 2 * Real.pi / 3 :=
  ⟨Result.witness_gap, Result.witness_exponent⟩

end

end ChemRelation

#print axioms ChemRelation.Result
#print axioms ChemRelation.exponent_composition
#print axioms ChemRelation.no_linear_normal_form
#print axioms ChemRelation.symmetricSlope_eq
#print axioms ChemRelation.witness
#print axioms ChemRelation.nonempty_hydrogenicSweep