import Statements

/-!
# TH-000177 → TH-000178 — relation entry point

Primary declaration: `ChemRelation.Result` (conditional composition).

The relation is proved inside the candidate space described in `report.json`:
the left Maxwell–Boltzmann speed density (TH-000177) and the right pure-gas
isotherm interface (TH-000178) are linked by the explicit kinetic-pressure
bridge premise `ChemRelation.bridgePremise`
`P V_m(P) = (1/3) N_A m ∫₀^∞ v² f(v) dv` together with the kernel identity
`R = N_A k_B`.  Under this bridge, the left second-moment theorem gives
`Z = 1`, which discharges the ideal-gas hypothesis of
`ACT.ideal_gas_fugacity_activity` and yields `φ = 1`, `a(P) = P/P°`.

Boundary facts: `ChemRelation.boundary_exclusion_point` (the right interface
alone also admits the non-ideal isotherm `ChemRelation.nonIdealIsotherm` with
`Z 1 = 2`) and `ChemRelation.witness_concrete` (a concrete ideal-gas instance
with `Z 2 = 1`, `φ 2 = 1`, `a(2) = 2 ≠ 1`).
-/

#print axioms ChemRelation.Result
#print axioms ChemRelation.boundary_exclusion_point
#print axioms ChemRelation.witness_concrete