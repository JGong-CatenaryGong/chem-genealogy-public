/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), proof entry module.

  虚时基态投影：证明入口模块.

  Re-exports the technical modules of `Proofs/`:

  * `Proofs/OrthoSeries.lean` — linear combinations `∑' i, f i • v i` over an orthonormal family;
  * `Proofs/Basic.lean` — spectral identities of the imaginary-time evolution;
  * `Proofs/ExpSeries.lean` — exponential series over an orthonormal family (convergence and
    differentiability in `τ`);
  * `Proofs/Manifold.lean` — the ground-state manifold and its orthogonal projection;
  * `Proofs/Dynamics.lean` — the Hamiltonian and the evolution equation.

  The card-facing statements live in `Statements.lean`, the concrete non-triviality checks in
  `Proofs/Examples.lean` and `Proofs/DynamicsChecks.lean`.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.OrthoSeries
import Proofs.Basic
import Proofs.ExpSeries
import Proofs.Manifold
import Proofs.Dynamics
