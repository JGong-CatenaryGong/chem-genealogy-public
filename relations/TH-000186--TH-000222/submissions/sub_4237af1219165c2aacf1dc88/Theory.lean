import Definitions
import Statements
import Proofs

/-!
# ChemRelation — entry module

Relation exploration between:
* Left: **TH-000186** — Metropolis Canonical Sampling and Detailed Balance
  (`sub_7636f9afa8613a2de9c7987e`, version 1);
* Right: **TH-000222** — Trotter Ring-Polymer Representation of the Quantum
  Partition Function (`sub_415d78cf808f59361e142514`, version 1).

Primary declaration: `ChemRelation.Result` (statement `ChemRelation.ResultStatement`),
a `resultEquivalence` on the shared commuting/diagonal canonical sector:
for `PIMD.diagonalHamiltonian (d+1) t v` (commuting `T = diag t`, `V = diag v`) with
`β > 0` and every bead number `P > 0`, Left's canonical Boltzmann partition function
`M.partition` for energies `t i + v i` equals Right's `PIMD.ringPartition`,
`PIMD.quantumPartition`, and `PIMD.ringPolymerPartition` (at `n+1` beads), and Left's
stationary Boltzmann distribution `M.pi` (preserved by Left's Metropolis transition
kernel `M.P` and every iterate of `M.step`) is the normalized Boltzmann–Gibbs
probability distribution associated with that common partition function.

Candidate bridges tested and formally refuted (`status: excluded`): proposal
independence of Left's transition kernel (`BP3`), universal finite-`P` bead-number
independence of `ringPartition` for arbitrary Hermitian `H` (`BP4`, refuted on the
noncommuting Pauli Hamiltonian `Hnc` where `Z_1 ≠ Z_2` while `[T, V] ≠ 0`), and the
zero-bead `P = 0` extension (`BP5`). Unproved/unclaimed regimes: convergence of the
Metropolis chain to `π` from non-stationary initial distributions (Left's open
premise gap), general noncommuting Hilbert-space path integrals, and unproved
asymptotic Trotter error estimates (Right's premise gaps). These negative results
are recorded in `report.json` and are not assertions of "unrelatedness".
-/

namespace ChemRelation

#print axioms Result
#print axioms proposalDistinguishability
#print axioms beadDependenceBoundary
#print axioms zeroBeadBoundary
#print axioms convention_holds
#print axioms witness_instance
#print axioms swap_ringPartition_eq_of_bridge

/-- Bundled relation theorem combining the primary result, all proved boundary
statements, the unit convention, and the concrete non-vacuity witness. -/
theorem relation_bundle :
    ResultStatement ∧ ProposalDistinguishabilityStatement ∧
      BeadDependenceBoundaryStatement ∧ ZeroBeadBoundaryStatement ∧
      ConventionStatement ∧ WitnessStatement :=
  ⟨Result, proposalDistinguishability, beadDependenceBoundary, zeroBeadBoundary,
    convention_holds, witness_instance⟩

end ChemRelation
