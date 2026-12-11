/-
ChemLean relation package — entry file.

Task: `job_505b67418ed03d1dd0f721ea` (explore_relation).
Left:  TH-000088 Thomas–Reiche–Kuhn oscillator-strength sum rule (v3).
Right: TH-000097 Multiexponential decay lifetime moments and ordering (v3).

The package proves a `conditionalComposition`: the left sum rule normalizes the spectral
weights, the right ordering theorem is applied to the induced multiexponential model, and
the composition yields a spectral Cauchy–Schwarz inequality on the left data.  See
`Statements.lean` for the main declaration `ChemRelation.Result` and the concrete witness
`ChemRelation.witness_three_level`.
-/
import Definitions
import Proofs
import Statements
