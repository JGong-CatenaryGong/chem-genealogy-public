import Proofs.LeftInterface
import Proofs.RightInterface
import Definitions
import Proofs
import Statements

/-!
# Photon-counting quantum yield × heterogeneous local-decay confinement

Relation exploration between

* `TH-000232` v1 (`PHOTONQY.*`, submission `sub_f0e9b14af6e063dd9a1c63b4`):
  photon-counting quantum yield of a single prompt emitting state, and
* `TH-000255` v1 (`AIEHET.*`, submission `sub_a96722dc7a3b399e50b76b60`):
  amorphous / disordered aggregate heterogeneous confinement as a finite
  heterogeneous local-decay model.

Verdict: `proved` / `regimeLimit`. Under the normalization `I(t) = N(t)/N0`
and the singleton-environment identification `ι = Unit`, `w = 1`,
`λ = kr + knr`, the left single-state theory is exactly the homogeneous
(zero-variance, `curvatureInvariant = 0`) degenerate case of the right
heterogeneous theory: `meanRate = totalRate`, `lifetime = meanRate⁻¹`, and
`Φ = kr / meanRate`. Conversely, any right model with vanishing curvature
invariant and strictly positive mean rate is reproduced by a left single-state
model. The curvature invariant is a strict distinguishability criterion: the
right homogeneous witness has curvature invariant `1 > 0` and cannot be
represented by any left single-state normalized population. Candidate universal
radiative/nonradiative splits of the right's local rates are excluded by the
zero-rate environment of that witness.

Main declaration: `ChemRelation.Result`.
-/
