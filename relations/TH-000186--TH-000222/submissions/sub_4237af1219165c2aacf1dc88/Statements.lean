import Definitions

/-!
# ChemRelation — statements

Relation kind: `resultEquivalence` (`status: proved`) on the commuting/diagonal
canonical sector, together with formally proved compatibility boundaries and
non-vacuity witnesses.

* Primary statement: `ChemRelation.ResultStatement`, proved by
  `ChemRelation.Result` in `Proofs.lean`.  On Right's diagonal submodel
  `PIMD.diagonalHamiltonian (d+1) t v` (`T = diag t`, `V = diag v`, hence commuting),
  with `0 < β` and bead number `P > 0`, and for Left's chain with energy
  `t i + v i` and inverse temperature `β` (carrying ANY symmetric proposal `q`
  via `ChemRelation.spectralChain`), Left's canonical partition function
  `M.partition` equals Right's `PIMD.ringPartition`, `PIMD.quantumPartition`,
  and `PIMD.ringPolymerPartition` (for `n+1` beads), and Left's stationary
  distribution `M.pi` is the normalized Boltzmann–Gibbs probability distribution
  whose normalizer is that common partition function (with detailed balance,
  stationarity, positivity, normalization, and invariance under every iterate of
  Left's chain holding by Left's own theorems).
* Boundary / exclusion statements: refutations of candidate bridges
  `proposalBridgePremise` (BP3), `beadIndependenceBridgePremise` (BP4), and
  `zeroBeadBridgePremise` (BP5), noncommutativity of `Hnc`, proposal-kernel
  distinguishability of `chainA4` vs `chainB4` sharing the same `π`, and the
  `P = 0` trace formula `ringPartition_zero`.
* Non-vacuity statement: `ChemRelation.WitnessStatement` (`ChemRelation.witness_instance`
  instantiates `Result` on a concrete non-uniform 4-state chain with energies
  `0, 1, 0, 1`, `β = 1`, `P = 2`, pairwise-swap proposals).
-/

open scoped BigOperators Matrix.Norms.Frobenius

namespace ChemRelation

noncomputable section

/-- Primary `resultEquivalence` statement between TH-000186 (Metropolis canonical
sampling) and TH-000222 (Trotter ring-polymer partition function) on the shared
diagonal/commuting canonical sector with matched energy and inverse temperature
(BP1 discharged by `spectralChain`, unit convention BP2). -/
def ResultStatement : Prop :=
  ∀ {d : ℕ} (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (P : ℕ) (_hP : 0 < P)
    (n : ℕ) (S : SymProposal (Fin (d + 1))),
    (((spectralChain t v β hβ S).partition : ℂ)) = PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P
    ∧ (((spectralChain t v β hβ S).partition : ℂ)) = PIMD.quantumPartition (PIMD.diagonalHamiltonian (d + 1) t v) β
    ∧ (((spectralChain t v β hβ S).partition : ℂ)) = PIMD.ringPolymerPartition (PIMD.diagonalHamiltonian (d + 1) t v) β (n + 1)
    ∧ (((spectralChain t v β hβ S).partition : ℂ)) = ((PIMD.heatOp (PIMD.diagonalHamiltonian (d + 1) t v).T (β / P) * PIMD.heatOp (PIMD.diagonalHamiltonian (d + 1) t v).V (β / P)) ^ P).trace
    ∧ (spectralChain t v β hβ S).partition = (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction
    ∧ (spectralChain t v β hβ S).ensemble.partitionFunction = (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction
    ∧ (∀ i : Fin (d + 1), (spectralChain t v β hβ S).pi i = (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).prob i)
    ∧ (∀ i : Fin (d + 1), ((spectralChain t v β hβ S).pi i : ℂ) * PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P = ((Real.exp (-(β * (t i + v i))) : ℝ) : ℂ))
    ∧ ((∀ x y : Fin (d + 1), (spectralChain t v β hβ S).pi x * (spectralChain t v β hβ S).P x y = (spectralChain t v β hβ S).pi y * (spectralChain t v β hβ S).P y x)
      ∧ (∀ y : Fin (d + 1), ∑ x, (spectralChain t v β hβ S).pi x * (spectralChain t v β hβ S).P x y = (spectralChain t v β hβ S).pi y)
      ∧ (∀ x : Fin (d + 1), 0 < (spectralChain t v β hβ S).pi x)
      ∧ ((∑ x : Fin (d + 1), (spectralChain t v β hβ S).pi x) = 1)
      ∧ (∀ x : Fin (d + 1), ∑ y, (spectralChain t v β hβ S).P x y = 1)
      ∧ (∀ m : ℕ, ((spectralChain t v β hβ S).step^[m]) (spectralChain t v β hβ S).pi = (spectralChain t v β hβ S).pi))
    ∧ (∀ A : Fin (d + 1) → ℝ, (spectralChain t v β hβ S).equilibriumAverage A = ∑ i, (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).prob i * A i)
    ∧ (∀ x y : Fin (d + 1), (spectralChain t v β hβ S).accept x y / (spectralChain t v β hβ S).accept y x = Real.exp (-(β * ((t y + v y) - (t x + v x)))))
    ∧ (∀ x y : Fin (d + 1), (spectralChain t v β hβ S).weight x * (spectralChain t v β hβ S).accept x y = (spectralChain t v β hβ S).weight y * (spectralChain t v β hβ S).accept y x)
    ∧ (∀ M' : Metropolis.Chain (Fin (d + 1)), bridgePremise M' t v β → (M'.partition : ℂ) = PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P)

/-- Boundary statement for BP3 (`excluded`): the transition kernel `M.P` is not
determined by the shared target distribution — two valid chains with identical
`π` and `partition` have different transition matrices `P`, while both satisfy
detailed balance and stationarity. -/
def ProposalDistinguishabilityStatement : Prop :=
  ¬ proposalBridgePremise ∧
    chainA4.pi = chainB4.pi ∧
    chainA4.partition = chainB4.partition ∧
    chainA4.P ≠ chainB4.P ∧
    (∀ x y, chainA4.pi x * chainA4.P x y = chainA4.pi y * chainA4.P y x) ∧
    (∀ y, ∑ x, chainA4.pi x * chainA4.P x y = chainA4.pi y) ∧
    (∀ x y, chainB4.pi x * chainB4.P x y = chainB4.pi y * chainB4.P y x) ∧
    (∀ y, ∑ x, chainB4.pi x * chainB4.P x y = chainB4.pi y)

/-- Boundary statement for BP4 (`excluded`): on Right's diagonal submodel `Z_1 = Z_2`
(bead-number independence at fixed `β = 1`), but on the explicit noncommuting
Hamiltonian `Hnc` (`[T, V] ≠ 0`) `Z_1 ≠ Z_2`, so no `P`-free Left chain partition
function `M.partition` equals `ringPartition Hnc 1 P` at both `P = 1` and `P = 2`.
Unconditional `beadIndependenceBridgePremise` is refuted. -/
def BeadDependenceBoundaryStatement : Prop :=
  (¬ beadIndependenceBridgePremise) ∧
    Hnc.T * Hnc.V ≠ Hnc.V * Hnc.T ∧
    (∀ t v : Fin 2 → ℝ,
      PIMD.ringPartition (PIMD.diagonalHamiltonian 2 t v) 1 1 =
      PIMD.ringPartition (PIMD.diagonalHamiltonian 2 t v) 1 2) ∧
    (∀ M : Metropolis.Chain (Fin 2), ¬
      ((M.partition : ℂ) = PIMD.ringPartition Hnc 1 1 ∧
       (M.partition : ℂ) = PIMD.ringPartition Hnc 1 2))

/-- Boundary statement for BP5 (`excluded`): `ringPartition` at `P = 0` is the trace
of the identity matrix (`(d : ℂ)`), not the canonical Boltzmann partition function;
the `P = 0` extension `zeroBeadBridgePremise` is refuted. -/
def ZeroBeadBoundaryStatement : Prop :=
  (∀ {d : ℕ} (H : PIMD.SplitHamiltonian d) (β : ℝ),
    PIMD.ringPartition H β 0 = (d : ℂ)) ∧
    ¬ zeroBeadBridgePremise

/-- Unit-convention statement (BP2, `convention`): proved in Lean. -/
def ConventionStatement : Prop :=
  ∀ {d : ℕ} (β : ℝ) (hβ : 0 < β) (t v : Fin (d + 1) → ℝ),
    conventionBridgePremise β hβ t v

/-- Concrete non-vacuity witness statement: take `d = 3` (`Ω = Fin 4`), `t = 0`,
`v = witnessE4` (so total energies are `0, 1, 0, 1` — non-uniform Boltzmann
weights), `β = 1`, `P = 2`, `n = 1`, and pairwise-swap proposals
`pairSwapProposal4`.  The chain's partition function is `1 + 3 exp(-1)`, its
stationary probabilities are non-uniform (`pi 0 ≠ pi 1`), and the full
`ResultStatement` conclusion holds at this concrete instance. -/
def WitnessStatement : Prop :=
  ((spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).partition =
    1 + 3 * Real.exp (-1 : ℝ)) ∧
  ((spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 0 ≠
    (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 1) ∧
  (0 < (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 0 ∧
   0 < (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 1 ∧
   (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 0 +
    (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 1 +
    (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 2 +
    (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi 3 = 1) ∧
  (((spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).partition : ℂ) =
    PIMD.ringPartition (PIMD.diagonalHamiltonian 4 (fun _ => (0 : ℝ)) witnessE4) 1 2) ∧
  (((spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).partition : ℂ) =
    PIMD.quantumPartition (PIMD.diagonalHamiltonian 4 (fun _ => (0 : ℝ)) witnessE4) 1)

end

end ChemRelation
