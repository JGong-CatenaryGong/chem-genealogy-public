/-
  Theory TH-000055 — Hückel Molecular-Orbital Theory (HMO)
  Definitions.

  The theory treats the π electrons of a planar conjugated hydrocarbon with the
  LCAO approximations
    $$H_{ii} = \alpha, \qquad H_{ij} = \beta \text{ for bonded pairs},\qquad
      H_{ij} = 0 \text{ otherwise},\qquad S_{ij} = \delta_{ij}.$$
  The π orbital energies $E$ solve the secular equation
  $$\det\left(H_{ij} - E\,\delta_{ij}\right) = 0.$$
  This file defines the Hückel Hamiltonian matrix, the zero-overlap secular
  determinant and the three-carbon-chain model used in the theory card.
-/
import Mathlib

namespace Huckel
namespace HMO

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The zero-overlap approximation $S_{ij} = \delta_{ij}$: the overlap matrix is
the identity matrix. -/
def overlapMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1

@[simp] theorem overlapMatrix_apply (n : ℕ) (i j : Fin n) :
    overlapMatrix n i j = if i = j then (1 : ℝ) else 0 := by
  simp [overlapMatrix, Matrix.one_apply]

/-- The Hückel Hamiltonian matrix assembled from the LCAO approximations:
$H_{ii} = \alpha$ (Coulomb integral), $H_{ij} = \beta$ for bonded atom pairs
(resonance integral), and $H_{ij} = 0$ for non-bonded pairs. -/
def hamiltonian (α β : ℝ) (bonded : Fin n → Fin n → Prop) [DecidableRel bonded] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then α else if bonded i j then β else 0

/-- Diagonal matrix element: the Coulomb integral $H_{ii} = \alpha$. -/
theorem hamiltonian_diag (α β : ℝ) (bonded : Fin n → Fin n → Prop) [DecidableRel bonded]
    (i : Fin n) : hamiltonian α β bonded i i = α := by
  simp [hamiltonian]

/-- Off-diagonal matrix element for a bonded pair: the resonance integral
$H_{ij} = \beta$. -/
theorem hamiltonian_of_bonded (α β : ℝ) (bonded : Fin n → Fin n → Prop)
    [DecidableRel bonded] {i j : Fin n} (hij : i ≠ j) (hb : bonded i j) :
    hamiltonian α β bonded i j = β := by
  simp [hamiltonian, hij, hb]

/-- Off-diagonal matrix element for a non-bonded pair: $H_{ij} = 0$. -/
theorem hamiltonian_of_not_bonded (α β : ℝ) (bonded : Fin n → Fin n → Prop)
    [DecidableRel bonded] {i j : Fin n} (hij : i ≠ j) (hb : ¬ bonded i j) :
    hamiltonian α β bonded i j = 0 := by
  simp [hamiltonian, hij, hb]

/-- The secular determinant $\det\left(H_{ij} - E\,\delta_{ij}\right)$ of the
Hückel model, i.e. $\det(H - E\,\mathbf{1})$ because overlaps are neglected. -/
def secDet (H : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) : ℝ :=
  (H - E • (1 : Matrix (Fin n) (Fin n) ℝ)).det

/-- A number $E$ is a π orbital energy of the Hückel model iff it solves the
secular equation $\det\left(H_{ij} - E\,\delta_{ij}\right) = 0$. -/
def IsPiEnergy (H : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) : Prop :=
  secDet H E = 0

/-- The LCAO secular equations $(H - E\,\mathbf{1})c = 0$ for the coefficient
vector $c$ under zero overlap, equivalently $Hc = Ec$: the Hückel eigenvalue
problem for the π molecular orbital coefficients. -/
def secularEquation (H : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) (c : Fin n → ℝ) : Prop :=
  H.mulVec c = E • c

/-- There exists a nontrivial (nonzero-coefficient) LCAO solution at energy
$E$: the secular equations possess a nonzero coefficient vector. -/
def HasNontrivialSolution (H : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) : Prop :=
  ∃ c : Fin n → ℝ, c ≠ 0 ∧ secularEquation H E c

/-- Bond relation of the three-carbon chain: atoms `0, 1, 2` with bonds `0–1`
and `1–2`, no other bonds. -/
def chain3Bonded (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

instance chain3Bonded_decidable : DecidableRel chain3Bonded := by
  intro i j
  unfold chain3Bonded
  infer_instance

/-- Hückel Hamiltonian of the three-carbon chain. Its secular determinant has
matrix elements $\alpha - E$ on the diagonal and $\beta$ on the two bonds. -/
def chain3Hamiltonian (α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  hamiltonian α β chain3Bonded

/-- The π orbital energies of the three-carbon chain, in the order reported by
the theory card: $E = \alpha + \sqrt{2}\,\beta,\ \alpha,\ \alpha - \sqrt{2}\,\beta$. -/
def chain3OrbitalEnergies (α β : ℝ) : Fin 3 → ℝ :=
  ![α + Real.sqrt 2 * β, α, α - Real.sqrt 2 * β]

/-- LCAO coefficient vector of the bonding π orbital of the three-carbon
chain at energy $\alpha + \sqrt{2}\beta$. -/
def chain3BondingCoeffs : Fin 3 → ℝ := ![1, Real.sqrt 2, 1]

/-- LCAO coefficient vector of the nonbonding π orbital of the three-carbon
chain at energy $\alpha$. -/
def chain3NonbondingCoeffs : Fin 3 → ℝ := ![1, 0, -1]

/-- LCAO coefficient vector of the antibonding π orbital of the three-carbon
chain at energy $\alpha - \sqrt{2}\beta$. -/
def chain3AntibondingCoeffs : Fin 3 → ℝ := ![1, -Real.sqrt 2, 1]

/-- The total π energy is the sum over occupied orbitals,
$E_\pi = \sum_i n_i\,\varepsilon_i$, where $n_i$ is the occupation number of
the orbital with energy $\varepsilon_i$. -/
def totalPiEnergy (ε : Fin n → ℝ) (occ : Fin n → ℕ) : ℝ :=
  ∑ i, (occ i : ℝ) * ε i

/-- The delocalization energy is the total π energy measured relative to the
energy of the localized ethylene-like reference structure. -/
def delocalizationEnergy (E_total E_localized : ℝ) : ℝ :=
  E_total - E_localized

/-- Standard occupation of the three-carbon-chain π system with three π
electrons: two electrons in the lowest orbital, one in the next, none in the
highest. -/
def chain3Occupation : Fin 3 → ℕ := ![2, 1, 0]

/-- Energy of the localized ethylene-like reference for the three-carbon chain:
one ethylene π bond (two electrons in the bonding orbital of energy
$\alpha + \beta$) plus the remaining unpaired p electron at energy $\alpha$. -/
def chain3LocalizedEnergy (α β : ℝ) : ℝ := 2 * (α + β) + α

end

end HMO
end Huckel
