/-
  ChemLean relation — TH-000050 ⟷ TH-000079.  Statements module.

  The main declaration of this relation artifact is `ChemRelation.Result`
  (`Theory.lean`); the propositions below are its four components.
-/
import Definitions

open scoped Matrix BigOperators

namespace ChemRelation

open LinearVariation

/-- **Component 1 — model alignment.**  With the full site basis (zero
overlap) the left-hand secular equations of the Hückel matrix are *equivalent*
to the right-hand eigenvalue relation of the chain Hamiltonian.  This is the
decode statement: the two formalizations describe the same object. -/
def ModelAlignment : Prop :=
  ∀ (N : ℕ) (α β E : ℝ) (c : Fin N → ℝ),
    IsSecularSolution (huckelMatrix α β N) (fullSiteBasis N) E c ↔
      ∀ r, HMOSPEC.chainH α β c r = E * c r

/-- **Component 2 — the Hückel spectral data are secular data.**  Each chain
eigenpair `(chainEnergy α β j, chainCoeff j)` solves the left-hand secular
equations, and consequently its secular determinant vanishes (through the
left-hand theorem `LinearVariation.det_eq_zero_of_secular_solution`). -/
def SpectralDataIsSecular : Prop :=
  ∀ (N : ℕ) (α β : ℝ) (j : Fin N),
    IsSecularSolution (huckelMatrix α β N) (fullSiteBasis N) (huckelEnergy α β j)
        (huckelState j) ∧
      (secularMatrix (huckelMatrix α β N) (fullSiteBasis N) (huckelEnergy α β j)).det = 0

/-- **Component 3 — explicit two-site witness.**  On two sites with `α = 0`,
`β = 1` the bridged matrix is exactly the two-site Hückel matrix
`[[0,1],[1,0]]`, and the two closed-form energies are `1` and `-1`. -/
def TwoSiteIdentification : Prop :=
  huckelMatrix 0 1 2 = !![0, 1; 1, 0] ∧
    huckelEnergy 0 1 (0 : Fin 2) = 1 ∧
    huckelEnergy 0 1 (1 : Fin 2) = -1

/-- **Component 4 — the full-basis premise is essential (distinguishability).**
With a single trial function on the two-site chain the secular determinant
vanishes at `E = 0` but not at the Hückel energy `E = 1`; hence outside the
bridge premise the two theories are distinguishable, and the agreement of
component 2 is not a mathematical coincidence. -/
def FullBasisIsEssential : Prop :=
  IsSecularRoot (huckelMatrix 0 1 2) incompleteSiteBasis 0 ∧
    ¬ IsSecularRoot (huckelMatrix 0 1 2) incompleteSiteBasis 1

/-- The relation claim: the four components together. -/
def Claim : Prop :=
  ModelAlignment ∧ SpectralDataIsSecular ∧ TwoSiteIdentification ∧ FullBasisIsEssential

end ChemRelation
