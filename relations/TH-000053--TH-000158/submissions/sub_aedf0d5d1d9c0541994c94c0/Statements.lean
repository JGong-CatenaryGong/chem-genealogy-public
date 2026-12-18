import Definitions

/-!
# ChemRelation — statements

The relation is a `conditionalComposition` in a concrete one-orbital,
zero-mean-field Hartree–Fock model over the HOE number-basis state space. The
HOE eigenbasis solves the Fock and SCF equations, the HOE complete-spectrum
theorem classifies all Fock eigenvalues of the bridge operator, and the HOE
equal-spacing theorem gives the eigenvalue spacing.
-/

noncomputable section

namespace ChemRelation

open HFSCF HOE

/-- The occupied HOE number-basis vector `basis v` is a Fock eigenvector of the
bridge model with eigenvalue `E_v = (v+1/2)c`. -/
def fockEigenEquationStatement : Prop :=
  ∀ (c : ℝ) (v : ℕ),
    (hoeHFModelAt c v).fock (hoeHFModelAt c v).orbital (HOE.basis v) =
      (HOE.energy c v) • HOE.basis v

/-- Every bridge model at every number level is a Fock solution. -/
def fockSolutionStatement : Prop :=
  ∀ (c : ℝ) (v : ℕ), (hoeHFModelAt c v).IsFockSolution

/-- Every bridge model's occupied orbital is a self-consistent SCF fixed point. -/
def selfConsistentStatement : Prop :=
  ∀ (c : ℝ) (v : ℕ),
    (hoeHFModelAt c v).IsSelfConsistent (hoeHFModelAt c v).orbital

/-- Every nonzero eigenvector of the bridge Fock operator has an HOE eigenvalue
`E_v`; conversely the number basis supplies these eigenvectors. -/
def fockSpectrumStatement : Prop :=
  ∀ (c : ℝ) (ψ : HOE.State), ψ ≠ 0 → ∀ E : ℝ,
    hoeHamiltonianLin c ψ = E • ψ → ∃ v : ℕ, E = HOE.energy c v

/-- Consecutive Fock eigenvalues in the bridge model differ by `c`, matching the
HOE level spacing `ħω`. -/
def eigenvalueSpacingStatement : Prop :=
  ∀ (c : ℝ) (v : ℕ), HOE.energy c (v + 1) - HOE.energy c v = c

/-- Composite relation result. -/
def ResultStatement : Prop :=
  fockEigenEquationStatement ∧ fockSolutionStatement ∧ selfConsistentStatement ∧
    fockSpectrumStatement ∧ eigenvalueSpacingStatement

/-- Non-empty concrete witness at `c=1`, levels `v=0` and `v=1`: both bridge
models are Fock solutions, the Fock eigenvalues are `1/2` and `3/2`, and their
difference is `1`. -/
def witnessStatement : Prop :=
  (hoeHFModelAt 1 0).IsFockSolution ∧
  (hoeHFModelAt 1 1).IsFockSolution ∧
  (hoeHFModelAt 1 0).fock (hoeHFModelAt 1 0).orbital (HOE.basis 0) =
    ((1 / 2 : ℝ)) • HOE.basis 0 ∧
  (hoeHFModelAt 1 1).fock (hoeHFModelAt 1 1).orbital (HOE.basis 1) =
    ((3 / 2 : ℝ)) • HOE.basis 1 ∧
  (3 / 2 : ℝ) - (1 / 2 : ℝ) = 1

end ChemRelation
