import Proofs

/-!
# Relation artifact: Marcus Electron Transfer (TH-000034) ↔ Symmetry Factor (TH-000040)

Candidate space: the symmetric two-parabola locus `k_r = k_p` of the right
two-parabola model, bridged to the left Marcus reorganization energy by
`L = k_r/2`.  Main declaration: `ChemRelation.mainClaim`, proving
`ChemRelation.Result`.

The result is a *conditional composition*: on the symmetric locus the right
symmetry-factor theorem gives `β = 1/2`, the right crossing energy equals the
left Marcus barrier at zero driving force, and the left characterization applies
at the bridged reorganization energy.  Off that locus (asymmetric force
constants) the bridge fails, which is the stated boundary.
-/
