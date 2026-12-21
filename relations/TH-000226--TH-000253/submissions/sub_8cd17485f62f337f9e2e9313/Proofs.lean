/-
Proof layer of the TH-000226 ↔ TH-000253 relation package (`ChemRelation`).

`Statements.lean` already carries the proofs of the individual relation claims;
this module restates the relation-critical projections of `ChemRelation.Result`
for direct citation, adds the non-vacuity corollaries, and ends with the audit
trail (`#print axioms`) for the main declarations.
-/
import Statements

namespace ChemRelation

noncomputable section

/-- The joint witness inhabits the product candidate space `JointDatum`. -/
theorem nonempty_jointDatum : Nonempty JointDatum :=
  ⟨jointWitness⟩

/-- Non-vacuity: the concrete joint witness has denominator `−1` and exponent
`2π`. -/
theorem result_witness :
    jointWitness.M.referenceEnergy - jointWitness.P.configEnergy = -1 ∧
      AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha = 2 * Real.pi ∧
      0 < AIEDYN.gammaOf jointWitness.V jointWitness.hbar jointWitness.alpha :=
  ⟨Result.witness_denominator, Result.witness_gamma, (Result.right_main jointWitness).1⟩

/-- Exclusion of the candidate bridge `BR-TERM-GAMMA`, as a projection of the
main declaration. -/
theorem result_exclusion_term :
    ∀ (J : JointDatum) (v : ℝ),
      termEnergy J v ≠ AIEDYN.gammaOf J.V J.hbar J.alpha :=
  Result.no_term_equals_gamma

/-- Exclusion of the candidate bridge `BR-EXCITATION-SWEEP`, as a projection of
the main declaration. -/
theorem result_exclusion_sweep :
    ∀ (J : JointDatum),
      deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 = 0 ∧
        deriv (fun _t : ℝ => J.P.configEnergy - J.M.referenceEnergy) 0 ≠ J.alpha :=
  Result.no_static_excitation_as_sweep

/-- Dimensional exclusion of the `V²/Δ` shape bridge, as a projection of the
main declaration. -/
theorem result_exclusion_dimension :
    leftSecondOrderTermDimension ≠ rightExponentDimension :=
  Result.dim_left_term_ne_right_exponent

end

end ChemRelation

#print axioms ChemRelation.Result
#print axioms ChemRelation.left_main
#print axioms ChemRelation.right_main
#print axioms ChemRelation.no_term_equals_gamma
#print axioms ChemRelation.no_static_excitation_as_sweep
#print axioms ChemRelation.dim_left_term_ne_right_exponent
#print axioms ChemRelation.dim_left_denominator_ne_right_denominator
#print axioms ChemRelation.termEnergy_neg_amplitude
#print axioms ChemRelation.gammaOf_neg_coupling
#print axioms ChemRelation.termEnergy_surjective_nonpos
#print axioms ChemRelation.kernel_convention_shared
#print axioms ChemRelation.left_boundary
#print axioms ChemRelation.witness
#print axioms ChemRelation.jointly_satisfiable
#print axioms ChemRelation.nonempty_jointDatum