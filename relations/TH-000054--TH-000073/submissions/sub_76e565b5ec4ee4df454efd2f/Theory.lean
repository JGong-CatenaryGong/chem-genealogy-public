/-
  ChemRelation — root module of the relation artifact.

  Relation: TH-000054 LCAO Molecular-Orbital Theory and Bond Order
            (LCAO分子轨道理论与键级)
        ↔  TH-000073 Kohn–Sham Density-Functional Theory
           (Kohn–Sham密度泛函理论).

  Relation kind: `modelEquivalence`.

  Status: `proved` (conditional on the explicit bridge premise
  `ChemRelation.BridgeLinear`, which is a field-independent hypothesis, not an
  axiom).

  What is established / 建立的内容:
  * `ChemRelation.Result`: on every finite-collocation model `M` satisfying
    `BridgeLinear M`, the sampled Kohn–Sham eigen-equation is equivalent to
    the left `LCAO.Secular` and `LCAO.Stationary`; full one-occupied-index
    `KSDFT.selfConsistent` implies the sampled eigen-equation.
  * `ChemRelation.ShiftCorrespondence`: the right constant potential shift
    (`KSDFT.potential_shift_iff`) and the left `Secular` shift
    `H ↦ H + sS`, `E ↦ E + s` correspond exactly under the collocation matrix
    map `H_shift`.
  * `ChemRelation.Witness`: the concrete two-node indicator model, with
    `ψ(node0) = ψ(node1) = 1`, `ε = -1/2`, and full right self-consistency
    (`ChemRelation.Witness_selfConsistent`).
  * `ChemRelation.DistinguishableWithoutBridge`: concrete nonlinear-Laplacian
    models showing that the two sides are distinguishable when the bridge
    premise fails.

  What is NOT claimed / 未声称:
  * no claim that the LCAO bond-order prediction, Pauli filling or the
    bonding/antibonding labels are recovered from KSDFT; the right interface
    has no corresponding classification, so the `BO > 0` clause is outside the
    candidate space;
  * no claim that the continuous Laplacian, the exact exchange–correlation
    functional, global ground-state minimisation or the interacting
    ground-state density are recovered; the relation is at the level of the
    one-orbital eigen-equation;
  * no claim that the node matrix `S` is the continuous L2 overlap integral in
    general; the concrete witness uses a cardinal basis with `S = I`;
  * no claim that the two theories are interchangeable for numerical
    predictions or for all observables.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of TH-000054 v3
    (sub_cc40a018ed4c4a8b0e17fe64, commit
    7bd84b56da01352c23c81640bdd8c07f48c92e13);
  * `Proofs.RightInterface` — source-annotated interface copy of TH-000073 v3
    (sub_f8955ccb7ca41f17f0f273f6, commit
    28a27d8cc702f8000899c3cdd06c876ca8a4706d);
  * `Definitions` — shared `FiniteBasisData`, collocation matrices,
    `BridgeLinear`, density closure, self-consistency and shift;
  * `Proofs` — finite-basis expansion, residual identity, equivalence,
    self-consistency and shift lemmas;
  * `Proofs/Witness` — concrete two-node witness and nonlinear bridge-failure
    examples;
  * `Statements` — `OrbitalEquationStatement`, primary `Result`,
    `ShiftCorrespondence`, `Witness` and distinguishability statements.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace ChemRelation

end ChemRelation

/-! Axiom audit of the primary relation declaration and its supporting
theorems.  The expected output contains only `propext`, `Classical.choice`
and `Quot.sound` (or no axioms). -/
#print axioms ChemRelation.Result
#print axioms ChemRelation.ShiftCorrespondence
#print axioms ChemRelation.Witness
#print axioms ChemRelation.Witness_selfConsistent
#print axioms ChemRelation.Witness_values
#print axioms ChemRelation.OccupiedBalanceExpands
#print axioms ChemRelation.DistinguishableWithoutBridge
#print axioms ChemRelation.sampledEigen_iff_secular
#print axioms ChemRelation.sampledEigen_iff_stationary
#print axioms ChemRelation.ksSelfConsistent_sampledEigen
#print axioms ChemRelation.secular_shift_iff
#print axioms ChemRelation.ksSelfConsistent_shift_iff
#print axioms ChemRelation.occupied_balance_finite
#print axioms ChemRelation.occupied_balance_expand
#print axioms ChemRelation.H_shift
#print axioms ChemRelation.BridgeFailureDistinguishes
