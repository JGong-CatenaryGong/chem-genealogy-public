/-
Proof layer and audit trail for the TH-000053 v3 (HFSCF) ↔ TH-000216 v1 (SCI)
relation package (`ChemRelation`).

`Statements.lean` already carries the proofs of the individual relation claims;
this module adds non-vacuity corollaries and the projections of
`ChemRelation.Result` that the submission is checked against.

The `#print axioms` lines list the logical dependencies of the main declarations;
only the three standard principles (`propext`, `Classical.choice`, `Quot.sound`)
are expected.
-/
import Statements

namespace ChemRelation

open HFSCF SCI

noncomputable section

/-- Non-vacuity of the concrete witness: the `modelSingle` Rayleigh datum has
`E_exact = -4`, `E_HF = 0`, correlation energy `-4 < 0`, while the SCI second-order
estimate is `4/3 > 0`. -/
theorem nonempty_witness :
    (rayleighHFRayleigh modelSingleDatum).Eexact = -4 ∧
    (rayleighHFRayleigh modelSingleDatum).EHF = 0 ∧
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy = -4 ∧
    (SCI.modelSingle).ePT2 = 4 / 3 ∧
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy ≠ (SCI.modelSingle).ePT2 :=
  ⟨modelSingleDatum_Eexact, modelSingleDatum_EHF, modelSingleDatum_corr,
    SCI.modelSingle_ePT2, modelSingleDatum_corr_ne_ePT2⟩

/-- Projection of `ChemRelation.Result`: HF variational bound for the Rayleigh
realization. -/
theorem result_rayleigh {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) :
    (rayleighHFRayleigh D).Eexact ≤ (rayleighHFRayleigh D).EHF ∧
    (rayleighHFRayleigh D).EHF = D.T.rayleighQuotient D.hf :=
  Result.hf_rayleigh_realization D

/-- Projection of `ChemRelation.Result`: the SCI subspace bound at `span ℝ {hf}`
coincides with `E_HF`. -/
theorem result_span_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) :
    (⨅ x : {x : Submodule.span ℝ ({D.hf} : Set E) // x ≠ 0},
        D.T.rayleighQuotient ((x : Submodule.span ℝ ({D.hf} : Set E)) : E))
      = (rayleighHFRayleigh D).EHF :=
  Result.hf_bound_is_sci_span_bound D

/-- Projection of `ChemRelation.Result`: the composition chain
`E_exact ≤ E_S ≤ E_HF` for every subspace `S` containing the HF ray. -/
theorem result_chain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) (S : Submodule ℝ E) [Nontrivial S]
    (hS : Submodule.span ℝ ({D.hf} : Set E) ≤ S) :
    (⨅ x : {x : E // x ≠ 0}, D.T.rayleighQuotient (x : E)) ≤
        (⨅ x : {x : S // x ≠ 0}, D.T.rayleighQuotient ((x : S) : E)) ∧
    (⨅ x : {x : S // x ≠ 0}, D.T.rayleighQuotient ((x : S) : E)) ≤
        D.T.rayleighQuotient D.hf :=
  Result.composition_chain D S hS

/-- Projection of `ChemRelation.Result`: the coordinate operator of a full-CI
model represents `quadForm / dot`. -/
theorem result_ci_operator {Ref Ext : Type} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (v : EuclideanSpace ℝ (Ref ⊕ Ext)) :
    inner ℝ v (ciOperator M v) = SCI.FullCIModel.quadForm M (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) ∧
    ‖v‖ ^ 2 = SCI.FullCIModel.dot (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) ∧
    (ciOperator M).rayleighQuotient v
      = SCI.FullCIModel.quadForm M (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v)
          / SCI.FullCIModel.dot (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) :=
  Result.ci_coordinate_operator M v

/-- Projection of `ChemRelation.Result`: the concrete `modelSingle` witness. -/
theorem result_witness :
    (rayleighHFRayleigh modelSingleDatum).Eexact = -4 ∧
    (rayleighHFRayleigh modelSingleDatum).EHF = 0 ∧
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy = -4 ∧
    (rayleighHFRayleigh modelSingleDatum).Eexact < (rayleighHFRayleigh modelSingleDatum).EHF ∧
    (SCI.modelSingle).ePT2 = 4 / 3 ∧
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy ≠ (SCI.modelSingle).ePT2 :=
  Result.modelSingle_witness

/-- Projection of `ChemRelation.Result`: `correlationEnergy ≤ 0` always, while the
SCI second-order estimate is positive in `modelSingle`. -/
theorem result_corr_distinguish :
    (∀ {State : Type} (V : HFSCF.HFRayleigh State), V.correlationEnergy ≤ 0) ∧
    0 < (SCI.modelSingle).ePT2 :=
  Result.correction_distinguishability

end

end ChemRelation

#print axioms ChemRelation.iInf_rayleigh_span_singleton
#print axioms ChemRelation.hf_bound_chain
#print axioms ChemRelation.hf_bound_via_sci_span
#print axioms ChemRelation.inner_ciOperator
#print axioms ChemRelation.rayleigh_ciOperator
#print axioms ChemRelation.modelSingleDatum_Eexact
#print axioms ChemRelation.modelSingleDatum_EHF
#print axioms ChemRelation.corr_nonpos_ePT2_pos
#print axioms ChemRelation.Result