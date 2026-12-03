/-
  Hückel population, mobile bond order, total π energy, and free valence.

  The model is the finite-index algebraic core of the zero-differential-overlap
  Hückel treatment: `ι` indexes molecular orbitals, `ρ` indexes atomic sites,
  and `σ` indexes bonded pairs, each pair being listed once.  Coefficients are
  complex in general; the real-coefficient specialization is recorded in
  `Proofs/Support.lean` and `Statements.lean`.
-/
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open scoped BigOperators

namespace HMOPOP

variable {ι ρ σ : Type*}

/-- π-electron population at site `r`: `q_r = ∑_i n_i |c_{ri}|²`. -/
def population [Fintype ι] (c : ι → ρ → ℂ) (n : ι → ℝ) (r : ρ) : ℝ :=
  ∑ i, n i * Complex.normSq (c i r)

/-- The real cross term appearing in the complex bond-order definition. -/
def pairOverlap (c : ι → ρ → ℂ) (i : ι) (r s : ρ) : ℝ :=
  (star (c i r) * c i s + star (c i s) * c i r).re

/-- Mobile bond order between sites `r` and `s`:
`p_{rs} = 1/2 ∑_i n_i (c_{ri}^* c_{si} + c_{si}^* c_{ri})`. -/
def bondOrder [Fintype ι] (c : ι → ρ → ℂ) (n : ι → ℝ) (r s : ρ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, n i * pairOverlap c i r s

/-- Sum of the bond orders on all bonds incident to a given site.  The finite
type `σ` is an explicit once-per-bond index; each incident bond is counted once. -/
def incidentBondSum [Fintype σ] [DecidableEq ρ] (p : ρ → ρ → ℝ)
    (bondLeft bondRight : σ → ρ) (r : ρ) : ℝ :=
  ∑ e, if bondLeft e = r then p r (bondRight e)
    else if bondRight e = r then p r (bondLeft e) else 0

/-- Hückel free valence `F_r = √3 - ∑_{s~r} p_{rs}` at a conjugated carbon
center.  `√3` is the maximum bond-order capacity used in the Hückel index. -/
def freeValence [Fintype σ] [DecidableEq ρ] (p : ρ → ρ → ℝ)
    (bondLeft bondRight : σ → ρ) (r : ρ) : ℝ :=
  Real.sqrt 3 - incidentBondSum p bondLeft bondRight r

/-- Hückel orbital energy in the zero-differential-overlap model:
`α` on every diagonal element, `β` on each listed bonded pair, and zero
otherwise.  The second term is the sum of both oriented cross terms for each
bond because the Hamiltonian is Hermitian. -/
def orbitalEnergy [Fintype ι] [Fintype ρ] [Fintype σ]
    (α β : ℝ) (c : ι → ρ → ℂ) (bondLeft bondRight : σ → ρ) (i : ι) : ℝ :=
  α * (∑ r, Complex.normSq (c i r)) +
    β * (∑ e, pairOverlap c i (bondLeft e) (bondRight e))

/-- Total π energy as the occupation-weighted sum of the orbital energies. -/
def totalPiEnergy [Fintype ι] [Fintype ρ] [Fintype σ]
    (α β : ℝ) (c : ι → ρ → ℂ) (n : ι → ℝ)
    (bondLeft bondRight : σ → ρ) : ℝ :=
  ∑ i, n i * orbitalEnergy α β c bondLeft bondRight i

/-- Total π-electron number `N_π = ∑_i n_i`. -/
def electronNumber [Fintype ι] (n : ι → ℝ) : ℝ :=
  ∑ i, n i

/-- Sum of bond orders over the listed bonded pairs, each pair once. -/
def bondOrderSum [Fintype σ] (p : ρ → ρ → ℝ)
    (bondLeft bondRight : σ → ρ) : ℝ :=
  ∑ e, p (bondLeft e) (bondRight e)

/-- Orthonormality of the Hückel orbitals:
`∑_r c_{ri}^* c_{rj} = δ_{ij}`. -/
def orthonormal [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (c : ι → ρ → ℂ) : Prop :=
  ∀ i j, (∑ r, star (c i r) * c j r) = if i = j then (1 : ℂ) else 0

/-- Normalization of every Hückel orbital, the diagonal part of orthonormality. -/
def normalized [Fintype ι] [Fintype ρ] (c : ι → ρ → ℂ) : Prop :=
  ∀ i, (∑ r, Complex.normSq (c i r)) = 1

/-- A real coefficient array regarded as a complex array. -/
def realCoefficients (c : ι → ρ → ℝ) : ι → ρ → ℂ :=
  fun i r => (c i r : ℂ)

/-! ## Concrete non-vacuity data (3-4-5 ethylene-like witness) -/

/-- A concrete normalized two-site, two-orbital coefficient array using the
Pythagorean triple `(3, 4, 5)`. -/
def ethyleneCoeff (i r : Fin 2) : ℝ :=
  if i = 0 then (if r = 0 then 3 / 5 else 4 / 5)
  else (if r = 0 then -4 / 5 else 3 / 5)

/-- Occupations for the neutral two-electron witness: the first orbital is
doubly occupied and the second is empty. -/
def ethyleneOccupation (i : Fin 2) : ℝ :=
  if i = 0 then 2 else 0

/-- The single bond of the witness connects site `0` to site `1`. -/
def ethyleneBondLeft (_ : Unit) : Fin 2 := 0

/-- The single bond of the witness connects site `0` to site `1`. -/
def ethyleneBondRight (_ : Unit) : Fin 2 := 1

end HMOPOP
