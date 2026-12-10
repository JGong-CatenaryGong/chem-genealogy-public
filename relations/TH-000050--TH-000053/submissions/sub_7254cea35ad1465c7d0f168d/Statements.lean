import Proofs
import Mathlib.Tactic.NormNum

/-!
# Relation statement, concrete witness and compatibility boundary

* `ChemRelation.Result`: the relation statement (premise discharge + the right
  endpoint's bound and correlation-energy conclusions on the assembled record).
* Concrete nonempty instance on `Fin 1` (`witnessA`, `witnessF`, `witnessC`,
  `witnessR`) where every quantity evaluates to `3` and the correlation energy to `0`.
* Compatibility boundary: outside the admissible set the premise fails
  (`exclusion_no_admissibility`).
-/

namespace ChemRelation

open LinearVariation HFSCF
open Matrix

/-! ### Concrete nonempty instance on `Fin 1`

The exact Hamiltonian is the `1 × 1` matrix with entry `3`, the single basis function
is the constant `1`, and the spectral resolution has the single level `3` with
eigenvector `1`.  Everything evaluates by computation: the Rayleigh quotient is `3`,
the bound is `3 ≤ 3`, and the correlation energy is `0`. -/

/-- Exact Hamiltonian of the witness: the `1 × 1` matrix with entry `3`. -/
def witnessA : ExactHamiltonian 1 := fun _ _ => 3

/-- Basis function of the witness: the constant `1`. -/
def witnessF : BasisFunctions 1 1 := fun _ _ => 1

/-- Coefficient vector of the witness. -/
def witnessC : Fin 1 → ℝ := fun _ => 1

/-- Exact spectral data of the witness. -/
noncomputable def witnessR : SpectralResolution witnessA where
  dim_pos := by norm_num
  energy := fun _ => 3
  ground := fun _ => le_rfl
  eigenvec := fun _ _ => 1
  orthonorm := by
    intro i j
    fin_cases i
    fin_cases j
    simp [dotProduct]
  eigen := by
    intro k
    ext i
    fin_cases i
    simp [witnessA, Matrix.mulVec, dotProduct]
  complete := by
    intro x
    ext i
    fin_cases i
    simp [dotProduct]

/-- Witness admissibility: the overlap denominator at `witnessC` is `1 ≠ 0`. -/
theorem witnessC_admissible : overlapDenominator witnessF witnessC ≠ 0 := by
  simp [overlapDenominator, trialState, witnessF, witnessC, Matrix.mulVec, dotProduct]

/-- Witness value: the Rayleigh quotient at `witnessC` is `3`. -/
theorem witness_value : variationalEnergy witnessA witnessF witnessC = 3 := by
  simp [variationalEnergy, energyNumerator, overlapDenominator, trialState, witnessA,
    witnessF, witnessC, Matrix.mulVec, dotProduct]

/-- Witness bound: the exact ground `3` is at most the trial energy `3`. -/
theorem witness_bound : lvGround witnessR ≤ variationalEnergy witnessA witnessF witnessC :=
  lv_ground_le_energy witnessR witnessF witnessC witnessC_admissible

/-- Witness value of the HF energy of the assembled record. -/
theorem witness_EHF :
    (lvHF witnessA witnessF witnessR witnessC witnessC_admissible).EHF = 3 := by
  unfold HFRayleigh.EHF
  exact witness_value

/-- Witness correlation energy: with the exact level equal to the trial energy, the
assembled HF record has zero correlation energy. -/
theorem witness_corr :
    (lvHF witnessA witnessF witnessR witnessC witnessC_admissible).correlationEnergy = 0 := by
  have hE : (lvHF witnessA witnessF witnessR witnessC witnessC_admissible).energy witnessC = 3 :=
    witness_value
  have hX : (lvHF witnessA witnessF witnessR witnessC witnessC_admissible).Eexact = 3 := by
    show witnessR.energy witnessR.lowest = 3
    rfl
  have hhf : (lvHF witnessA witnessF witnessR witnessC witnessC_admissible).hf = witnessC := rfl
  unfold HFRayleigh.correlationEnergy HFRayleigh.EHF
  rw [hhf, hX, hE]
  norm_num

/-! ### Excluded boundary: without admissibility the premise fails

The variational premise is a theorem only on admissible (nonvanishing overlap
denominator) coefficient vectors.  At the zero coefficient vector the Rayleigh
quotient degenerates to `0/0 = 0`, and `E0 ≤ 0` is false for the positive ground
energy of the witness — this is the compatibility boundary of the relation. -/

/-- The zero coefficient vector is not admissible. -/
theorem zero_not_admissible : ¬ (CoefficientAdmissible witnessF (fun _ => 0)) := by
  intro h
  exact h (by
    simp [overlapDenominator, trialState, witnessF, Matrix.mulVec, dotProduct])

/-- The Rayleigh quotient at the zero coefficient vector is `0`. -/
theorem zero_value : variationalEnergy witnessA witnessF (fun _ => 0) = 0 := by
  simp [variationalEnergy, energyNumerator, overlapDenominator, trialState, witnessA,
    witnessF, Matrix.mulVec, dotProduct]

/-- Boundary witness: without admissibility the variational premise fails. -/
theorem exclusion_no_admissibility :
    ¬ (lvGround witnessR ≤ variationalEnergy witnessA witnessF (fun _ => 0)) := by
  rw [zero_value]
  show ¬ ((3 : ℝ) ≤ 0)
  norm_num

/-- The relation result: the left theorem discharges the right premise, and on the
assembled record the right endpoint's bound and correlation-energy conclusions hold. -/
theorem Result {M N : ℕ} {A : ExactHamiltonian M} (R : SpectralResolution A)
    (F : BasisFunctions M N) (hf : Fin N → ℝ) (hden : overlapDenominator F hf ≠ 0) :
    IsVariationalPremise (CoefficientAdmissible F) (variationalEnergy A F) (lvGround R) ∧
      lvGround R ≤ (lvHF A F R hf hden).EHF ∧
      (lvHF A F R hf hden).correlationEnergy ≤ 0 ∧
      (lvHF A F R hf hden).EHF ≤ variationalEnergy A F hf :=
  ⟨premise_discharged R F, lvHF_bound R F hf hden, lvHF_corr_nonpos R F hf hden, le_rfl⟩

end ChemRelation
