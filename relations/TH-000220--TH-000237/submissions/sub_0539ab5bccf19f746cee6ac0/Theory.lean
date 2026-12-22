import Proofs

/-!
# ChemRelation — relation between TH-000220 (VPT2) and TH-000237 (TICT)

**Relation kind: `distinguishability` (status: `proved`).**

Left (`TH-000220`, namespace `VPT2`) formalizes asymmetric-top nondegenerate
VPT2 vibrational energies in wavenumber units (`cm^-1`), the anharmonicity
constants `χ_rs` of Eqs. (23)–(24), the zero-point formula under the uniform
nonresonance predicate `VPT2.Regular M`, and resonance-denominator failure
theorems.

Right (`TH-000237`, namespace `TICT`) formalizes an agent-specified two-state
LE*–CT* torsional network: topological path exclusion `TICT.NoCTPath`,
Arrhenius CT rates `k_CT(D) = A e^{-G(D)/(R T)}` in `s⁻¹` (molar barriers in
`J/mol`), and dimensionless LE emission yields `Y_LE = k_r/(k_r+k_nr+k_CT)`
under dark-CT* and irreversible-transfer assumptions.

## What is proved (`ChemRelation.Result`, `ChemRelation.ResultStatement`)

* **Observable range separation**: for every TICT parameter choice with
  `0 < A`, `0 < k_r`, `0 ≤ k_nr` (and every real `T`), TICT's yields at its own
  `TICT.kCT` rates lie strictly in `(0, 1)`.  On concrete `Regular` VPT2
  models, `VPT2.anharmonicZeroPoint` takes values `-1` and `1` and
  `VPT2.zeroPointEnergy` takes values `-1/2` and `3/2` — all outside `(0, 1)`.
* **Joint gate compatibility without interchangeability**: when
  `VPT2.Regular M` and TICT's hypotheses (`D_agg ∩ Θ = ∅`, `G D_sol < G D_agg`)
  hold simultaneously, both sides' exact theorems hold side by side (VPT2 ZPE
  formula and `χ` symmetry; TICT path exclusion, CT rate ordering, and yield
  enhancement; plus reachability monotonicity) while their yields and VPT2
  benchmark energies remain unequal.
* **Logical independence of applicability gates**: all four truth-table
  combinations of `(VPT2.Regular M, TICT gate)` are realized by concrete
  models (`RegimeIndependenceStatement`), and candidate gate equivalence
  BP4 is refuted in both directions.

## What is refuted (`excluded` candidate bridge premises)

* BP1 (`ChemRelation.bridgePremise`): `anharmonicZeroPoint M = Y_LE` — refuted
  on `oneModeModel (-64)` (`-1`) and `oneModeModel 64` (`+1`, while `Y_LE < 1`)
  for all admissible TICT rate parameters.
* BP2 (`ChemRelation.zpeYieldBridgePremise`): `zeroPointEnergy M = Y_LE` —
  refuted on `oneModeModel (-64)` (`-1/2 < 0`) and `oneModeModel 64` (`3/2 > 1`).
* BP3 (`ChemRelation.resonanceRateBridgePremise`): Fermi resonance
  `ω_s = 2 ω_r ↔ ¬ 0 < k_CT` — refuted because Fermi resonance occurs on
  `VPT2.resonantModel` while `k_CT > 0` always.
* BP4 (`ChemRelation.regimeBridgePremise`): `Regular M ↔ TICT gate` — refuted
  in both directions on explicit models.

BP5 (`conventionBridgePremise`, status `convention`) records and proves the
distinction of unit conventions (`cm^-1` vs `s⁻¹` / `J/mol` / `K` / unitless
yield).

Unconditional `modelEquivalence`, `resultEquivalence`, `implication`, or a
physical `regimeLimit` map between vibrational wavenumbers/force constants and
torsional free-energy barriers/Arrhenius rates are **not established** in the
candidate space of explicit interface maps: no shared state space or physical
unit exists, and the natural numerical/regime bridges are refuted above.
Negative search results are recorded in `report.json` without claiming that
the theories are "unrelated".
-/

namespace ChemRelation

#print axioms Result
#print axioms bridge_refutations
#print axioms regime_independence
#print axioms left_boundary
#print axioms right_boundary
#print axioms convention_holds
#print axioms applicability_nonimplication_witnesses
#print axioms witness_instance

/-- Bundled relation theorem combining all proved components (universe
polymorphic via automatic universe generalization on the conjunction). -/
theorem relation_bundle :
    ResultStatement ∧ BridgeRefutationStatement ∧ RegimeIndependenceStatement ∧
      LeftBoundaryStatement ∧ RightBoundaryStatement ∧
      conventionBridgePremise ∧ WitnessStatement :=
  ⟨Result, bridge_refutations, regime_independence, left_boundary, right_boundary,
    convention_holds, witness_instance⟩

end ChemRelation
