import Statements

/-!
# Entry module: `ChemRelation`

Re-exports the relation statement and the concrete witness of the LV → HF premise
dependency.
-/

namespace ChemRelation

open LinearVariation HFSCF

/-- Entry theorem: the relation result together with the concrete `Fin 1` witness. -/
theorem Theory_result {M N : ℕ} {A : ExactHamiltonian M} (R : SpectralResolution A)
    (F : BasisFunctions M N) (hf : Fin N → ℝ) (hden : overlapDenominator F hf ≠ 0) :
    (IsVariationalPremise (CoefficientAdmissible F) (variationalEnergy A F) (lvGround R) ∧
      lvGround R ≤ (lvHF A F R hf hden).EHF ∧
      (lvHF A F R hf hden).correlationEnergy ≤ 0 ∧
      (lvHF A F R hf hden).EHF ≤ variationalEnergy A F hf) ∧
      variationalEnergy witnessA witnessF witnessC = 3 ∧
      (lvHF witnessA witnessF witnessR witnessC witnessC_admissible).correlationEnergy = 0 :=
  ⟨Result R F hf hden, witness_value, witness_corr⟩

end ChemRelation
