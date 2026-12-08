/-
  ChemLean relation — TH-000050 (Linear Variation Method) ⟷ TH-000079
  (Hückel Chain and Ring Spectra).

  Bridge module.  Every symbol mapping of this relation is materialised here as
  an explicit definition, so that no mapping is hidden inside a tactic proof:

  * `huckelMatrix α β N`      — bridge premise BR1: the linear-variation exact
    Hamiltonian is taken to be the Hückel Hamiltonian of the chain, read through
    the operator `HMOSPEC.chainOperator` of the right-hand theory and the
    standard coordinate basis;
  * `fullSiteBasis N`         — bridge premise BR2: the trial functions are the
    full set of site orbitals, i.e. the overlap matrix is the identity;
  * `huckelState j`           — bridge premise BR3: the right-hand eigenvectors
    `HMOSPEC.chainCoeff j` are used as the left-hand trial coefficients;
  * `huckelEnergy α β j`      — bridge premise BR4: the right-hand energies
    `HMOSPEC.chainEnergy α β j` are used as the left-hand secular parameters.

  `incompleteSiteBasis` is the control basis used by the distinguishability
  lemma: a single trial function instead of the whole site space.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

open scoped Matrix BigOperators

namespace ChemRelation

/-- **BR1.**  The Hückel Hamiltonian of the right-hand theory, read as a
linear-variation exact Hamiltonian on the same finite-dimensional real space.
The matrix is the coordinate matrix of `HMOSPEC.chainOperator α β N` in the
standard basis `Pi.basisFun`, i.e. it has `α` on the diagonal and `β` between
nearest neighbours of the chain. -/
noncomputable def huckelMatrix (α β : ℝ) (N : ℕ) : LinearVariation.ExactHamiltonian N :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin N)) (Pi.basisFun ℝ (Fin N))
    (HMOSPEC.chainOperator α β N)

/-- **BR2.**  The full site basis: trial functions are the site orbitals
themselves, so the overlap matrix is the identity matrix.  This is the
zero-overlap assumption of the Hückel card and, at the same time, the
"complete trial space" condition under which the two theories have the same
secular problem. -/
def fullSiteBasis (N : ℕ) : LinearVariation.BasisFunctions N N := 1

/-- The control basis of the distinguishability lemma: one trial function
`(1, 0)` on the two-site chain instead of the full site space. -/
def incompleteSiteBasis : LinearVariation.BasisFunctions 2 1 := !![1; 0]

/-- **BR3.**  The right-hand eigenvectors, used as left-hand trial coefficients. -/
noncomputable def huckelState {N : ℕ} (j : Fin N) : Fin N → ℝ := HMOSPEC.chainCoeff j

/-- **BR4.**  The right-hand closed-form energies, used as left-hand secular
parameters. -/
noncomputable def huckelEnergy (α β : ℝ) {N : ℕ} (j : Fin N) : ℝ := HMOSPEC.chainEnergy α β j

/-- The left-hand secular matrix of the bridged problem at energy `E`. -/
noncomputable def huckelSecularMatrix (α β : ℝ) (N : ℕ) (E : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  LinearVariation.secularMatrix (huckelMatrix α β N) (fullSiteBasis N) E

end ChemRelation
