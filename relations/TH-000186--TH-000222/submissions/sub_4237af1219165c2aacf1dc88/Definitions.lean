import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — definitions, symbol mappings, and candidate bridge premises

Relation between:
* Left: **TH-000186** (Metropolis canonical sampling and detailed balance,
  namespace `Metropolis`, finite-state chain `Metropolis.Chain Ω` with canonical
  Boltzmann target `Metropolis.Chain.pi` and partition function
  `Metropolis.Chain.partition`);
* Right: **TH-000222** (Trotter ring-polymer representation of the quantum
  partition function, namespace `PIMD`, finite-dimensional Hermitian split
  Hamiltonians `PIMD.SplitHamiltonian d` with Trotter partition function
  `PIMD.ringPartition` and ring-polymer bead sum `PIMD.ringPolymerPartition`).

This module defines the symbol mapping from Right's diagonal spectral data
`(t, v, β)` to Left's finite-state Metropolis chains, and records the candidate
bridge premises tested in `Statements.lean` and `Proofs.lean`:
* `ChemRelation.bridgePremise` (BP1): energy / inverse-temperature identification;
* `ChemRelation.conventionBridgePremise` (BP2): natural-units real-scalar exponent
  convention;
* `ChemRelation.proposalBridgePremise` (BP3): candidate proposal independence of
  Left's transition kernel (tested and refuted);
* `ChemRelation.beadIndependenceBridgePremise` (BP4): candidate `P = 1` vs `P = 2`
  bead-number independence of `PIMD.ringPartition` at `β = 1` for arbitrary
  Hermitian `H` (tested and refuted on a noncommuting Hamiltonian);
* `ChemRelation.zeroBeadBridgePremise` (BP5): candidate extension of the diagonal
  partition-function equality to `P = 0` (tested and refuted).
-/

open scoped BigOperators Matrix.Norms.Frobenius

namespace ChemRelation

noncomputable section

/-! ## Symbol mappings and chain constructors -/

/-- A symmetric proposal kernel packaged with the four properties required by
`Metropolis.Chain` (TH-000186 interface assumption `A3`). -/
structure SymProposal (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  q : Ω → Ω → ℝ
  q_symm : ∀ x y, q x y = q y x
  q_diag : ∀ x, q x x = 0
  q_nonneg : ∀ x y, 0 ≤ q x y
  q_sum_eq_one : ∀ x, ∑ y, q x y = 1

/-- Build a Left `Metropolis.Chain` from energy data, positive inverse temperature,
and a packaged symmetric proposal kernel. -/
noncomputable def mkChain {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (E : Ω → ℝ) (β : ℝ) (hβ : 0 < β) (hne : Nonempty Ω)
    (S : SymProposal Ω) : Metropolis.Chain Ω where
  energy := E
  beta := β
  beta_pos := hβ
  nonempty := hne
  q := S.q
  q_symm := S.q_symm
  q_diag := S.q_diag
  q_nonneg := S.q_nonneg
  q_sum_eq_one := S.q_sum_eq_one

/-- Symbol map for configuration space: Left's `Ω` is mapped to Right's diagonal
spectral index set `Fin (d + 1)` used by `PIMD.spectralEnsemble`. -/
abbrev mappedStateSpace (d : ℕ) : Type := Fin (d + 1)

/-- Symbol map for energies: Left's configurational energy is mapped to the total
diagonal eigenenergy `t i + v i` of Right's `PIMD.diagonalHamiltonian`. -/
def mappedEnergy {d : ℕ} (t v : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ := t i + v i

/-- Canonical Metropolis chain on Right's diagonal spectral index set `Fin (d+1)`
with total diagonal energies `t i + v i`, inverse temperature `β`, and an arbitrary
packaged symmetric proposal `S`. -/
noncomputable def spectralChain {d : ℕ} (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β)
    (S : SymProposal (Fin (d + 1))) : Metropolis.Chain (Fin (d + 1)) :=
  mkChain (fun i => t i + v i) β hβ ⟨0⟩ S

/-- Symbol map casting Left's real partition function to Right's complex-valued
`PIMD.ringPartition` codomain. -/
noncomputable def leftPartitionC {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Metropolis.Chain Ω) : ℂ := (M.partition : ℂ)

/-! ## Bridge premises (`bridgePremise` and companions) -/

/-- BP1 (`discharged`): energy and inverse-temperature identification between an
arbitrary Left chain `M` on `Fin (d+1)` and Right's diagonal spectral data
`(t, v, β)`. Discharged in Lean for `spectralChain` (and used as an explicit
hypothesis only in conditional helper lemmas, never assumed by `Result`). -/
def bridgePremise {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) : Prop :=
  M.beta = β ∧ ∀ i, M.energy i = t i + v i

/-- BP2 (`convention`): natural-units exponent convention — Left's Boltzmann factor
`exp(-(β * E))` read at matched natural energy units equals the kernel
`DiscreteEnsemble.boltzmannWeight` of Right's `PIMD.spectralEnsemble` (unit
degeneracies, zero numerical unit conversion factor). -/
def conventionBridgePremise (β : ℝ) (hβ : 0 < β) (t v : Fin (d + 1) → ℝ) : Prop :=
  ∀ i : Fin (d + 1), Real.exp (-(β * (t i + v i))) =
    (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).boltzmannWeight i

/-- BP3 (`excluded`): candidate premise that Left's Metropolis transition kernel is
determined solely by `energy` and `beta` (independent of the symmetric proposal
`q`). Needed to identify Left's sampling kernel `M.P` with a unique operator
attached to the target ensemble; refuted in Lean by two distinct valid proposals
with identical `π` and `partition` but different `P`. -/
def proposalBridgePremise : Prop :=
  ∀ M1 M2 : Metropolis.Chain (Fin 4),
    (∀ x, M1.energy x = M2.energy x) → M1.beta = M2.beta → M1.P = M2.P

/-- BP4 (`excluded`): candidate universal bead-number independence of the finite-`P`
Trotter partition function at `β = 1` (`Z_1 = Z_2` for every Hermitian `H` in the
`2 × 2` model). True on Right's diagonal submodel, refuted on an explicit
noncommuting `H`. If `Z_1 ≠ Z_2`, a `P`-free Left partition function `M.partition`
cannot equal `ringPartition H β P` for every `P > 0`. -/
def beadIndependenceBridgePremise : Prop :=
  ∀ H : PIMD.SplitHamiltonian 2, PIMD.ringPartition H 1 1 = PIMD.ringPartition H 1 2

/-- BP5 (`excluded`): candidate extension of the diagonal partition-function
identity to `P = 0` on `Fin 2`. Refuted in Lean. -/
def zeroBeadBridgePremise : Prop :=
  ∀ (t v : Fin 2 → ℝ) (β : ℝ) (hβ : 0 < β) (S : SymProposal (Fin 2)),
    ((spectralChain t v β hβ S).partition : ℂ) =
      PIMD.ringPartition (PIMD.diagonalHamiltonian 2 t v) β 0

/-! ## Concrete witness proposals and models (non-vacuity and refutations) -/

/-- Deterministic swap proposal on `Fin 2`: `q x y = 1` iff `x ≠ y`. -/
def swapProposal2 : SymProposal (Fin 2) where
  q := fun x y => if x = y then 0 else 1
  q_symm := by
    intro x y
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  q_diag := by intro x; simp
  q_nonneg := by intro x y; by_cases h : x = y <;> simp [h]
  q_sum_eq_one := by
    intro x
    fin_cases x <;> norm_num [Fin.sum_univ_two]

/-- Pairwise-swap proposal on `Fin 4` pairing `0 ↔ 1` and `2 ↔ 3`. -/
def pairSwapProposal4 : SymProposal (Fin 4) where
  q := fun x y =>
    if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
      then 1 else 0
  q_symm := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num
  q_diag := by
    intro x
    fin_cases x <;> simp
  q_nonneg := by
    intro x y
    split <;> norm_num
  q_sum_eq_one := by
    intro x
    fin_cases x <;> norm_num [Fin.sum_univ_four]

/-- Uniform off-diagonal proposal on `Fin 4`: `q x y = 1/3` for `x ≠ y`. -/
def uniformProposal4 : SymProposal (Fin 4) where
  q := fun x y => if x = y then 0 else (1 / 3 : ℝ)
  q_symm := by
    intro x y
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  q_diag := by intro x; simp
  q_nonneg := by intro x y; by_cases h : x = y <;> simp [h]
  q_sum_eq_one := by
    intro x
    fin_cases x <;> norm_num [Fin.sum_univ_four]

/-- Concrete nonconstant energy function on `Fin 4` with `E 0 = 0`, `E 1 = 1`. -/
def witnessE4 : Fin 4 → ℝ := fun i => if i = 0 then 0 else 1

/-- Left Metropolis chain A on `Fin 4` with energies `witnessE4`, `β = 1`, and
pairwise-swap proposals. -/
noncomputable def chainA4 : Metropolis.Chain (Fin 4) :=
  mkChain witnessE4 1 one_pos ⟨0⟩ pairSwapProposal4

/-- Left Metropolis chain B on `Fin 4` with the SAME energies `witnessE4` and `β = 1`
but uniform off-diagonal proposals. -/
noncomputable def chainB4 : Metropolis.Chain (Fin 4) :=
  mkChain witnessE4 1 one_pos ⟨0⟩ uniformProposal4

/-! ## Explicit noncommuting `2 × 2` split Hamiltonian (Pauli `σ_z`, `σ_x`) -/

/-- `σ_z = diag(1, -1)` as a complex matrix. -/
def pauliZ : PIMD.Mat 2 :=
  Matrix.diagonal (fun i : Fin 2 => ((![(1 : ℝ), -1] i : ℝ) : ℂ))

/-- `σ_x = [[0, 1], [1, 0]]` as a complex matrix. -/
def pauliX : PIMD.Mat 2 := !![(0 : ℂ), 1; 1, 0]

/-- Hadamard similarity matrix `S = [[1, 1], [1, -1]]` diagonalizing `σ_x`. -/
def hadamardS : PIMD.Mat 2 := !![(1 : ℂ), 1; 1, -1]

/-- Explicit noncommuting split Hamiltonian `H = σ_z + σ_x` on `Fin 2`. -/
noncomputable def Hnc : PIMD.SplitHamiltonian 2 where
  T := pauliZ
  V := pauliX
  hT := PIMD.isHermitian_diagonal_ofReal ![1, -1]
  hV := by
    rw [Matrix.IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, Matrix.conjTranspose_apply]

end

end ChemRelation
