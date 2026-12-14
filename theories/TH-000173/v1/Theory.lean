import Statements
import Proofs

/-!
# Orbital Angular Momentum Quantization and Spherical Harmonics (TH-000173)

This artifact formalizes the spinless orbital angular momentum algebra on a
complex inner-product space.  Angular momentum components `Lx`, `Ly`, `Lz` are
symmetric endomorphisms satisfying `[Lx,Ly] = iℏ Lz`, `[Ly,Lz] = iℏ Lx`,
`[Lz,Lx] = iℏ Ly` with `ℏ = h/(2π)` taken from the shared kernel
`ChemLean.Kernel.PhysicalConstants`.

Main results:

* `LEIG.AngularMomentum.L2_comm_Lz` : `[L², Lz] = 0`.
* `LEIG.AngularMomentum.Lz_Lplus_apply` and
  `LEIG.AngularMomentum.Lz_Lminus_apply` : the ladder commutators
  `[Lz,L±] = ±ℏ L±`.
* `LEIG.AngularMomentum.orbital_angular_momentum_quantization` : for a nonzero
  joint eigenvector with `L² = l(l+1)ℏ²` and `Lz = mℏ`, the projection obeys
  `-l ≤ m ≤ l` and the ladder terminates at `m = l` (raising) or `m = -l`
  (lowering).
* `LEIG.AngularMomentum.multiplet_structure` : a lowest-weight vector generates
  a linearly independent ladder of `2l+1` states spanning a `2l+1`-dimensional
  multiplet, with the top of the ladder annihilated by `L+`.

The file `Proofs/Witness.lean` contains a concrete three-dimensional `l = 1`
model on `EuclideanSpace ℂ (Fin 3)` with explicit Hermitian matrices and a
`2l+1 = 3`-dimensional multiplet, providing a non-vacuity check.

The formalization is algebraic and abstract: it does not construct the
differential-operator realization of `L = r × p` on `L²(S²)`, nor the spherical
harmonics themselves.  These are recorded as premise gaps in `report.json`.
-/
