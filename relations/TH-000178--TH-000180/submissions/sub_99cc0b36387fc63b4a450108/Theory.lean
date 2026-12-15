import Proofs

/-!
# Relation TH-000178 (`ACT`) ↔ TH-000180 (`ChemLean.REGSOL`)

**Kind: `conditionalComposition`.**  The gas-phase fugacity/activity theory
(`ACT`) proves the normal form `μ = μ° + R T log a` for a pure gas on `P > 0`.
The binary regular-solution theory (`ChemLean.REGSOL`) supplies a molar Gibbs
energy of mixing whose component-1 partial molar potential
`g + (1-x) g' = R T log x + W (1-x)^2` is *proved* here to have exactly the ACT
shape with the positive activity `a₁ = x exp(W (1-x)^2/(R T))`.  Composing the two
gives the exact identity

`g''(x,T) = R T/(1-x) · d/dx log a₁(x)`,

hence the cross-theory criterion: **the spinodal `g'' = 0` is exactly the
stationarity of the ACT-style activity**, and `g'' > 0` is exactly the strict
increase of that activity.

The relation is *conditional* and does not identify the two theories: for a pure
gas with positive molar volume the ACT activity is strictly increasing in
pressure and can never be stationary (`act_no_stationary_activity`), while the
regular solution below `T_c` does have stationary activity
(`regsol_activity_stationary_exists`).  See `report.json` for the candidate
space, symbol mapping, bridge premises and the compatibility matrix.

Primary declaration: `ChemRelation.result`.
Entry module: `Theory`.
-/
