/-
  Theory TH-000049 — Variational Theorem (变分定理)
  Root module of the formalization artifact.

  Reported statement (Theory Card):
  For any normalized, well-behaved trial function $\varphi$ satisfying the
  boundary conditions of the problem, the variational integral
  $$E_{\varphi} = \langle \varphi | \hat{H} | \varphi \rangle
      = \int \varphi^{*} \hat{H} \varphi \, d\tau$$
  obeys $E_{\varphi} \ge E_{0}$, where $E_{0}$ is the true ground-state
  energy; equality holds if and only if $\varphi$ is the exact ground-state
  eigenfunction. The proof expands $\varphi$ in the complete set of
  eigenfunctions of $\hat{H}$ and uses $E_n \ge E_0$ for all $n$.

  Modules:
  * `Definitions` — the spectral model `SpectralHamiltonian` (complete
    orthonormal eigenbasis, eigenvalues with ground-state lower bound), the
    energy expectation `energyExpectation`, the well-behavedness predicate
    `IsWellBehaved` (finite expectation, form domain), and the ground-state
    eigenfunction predicate `IsGroundStateEigenfunction`.
  * `Statements` — the variational upper bound, the equality clause, and its
    non-degenerate form.
  * `Proofs.Spectral` — the expansion lemmas (Parseval for the eigenbasis,
    decomposition of the expectation around $E_0$, vanishing criterion for
    nonnegative sums).
  * `Proofs.Examples` — a concrete infinite-dimensional non-degenerate
    example and the required non-triviality checks.

  No physical bridge premise is invented: the complete orthonormal
  eigenbasis is the expansion device explicitly used in the reported proof,
  and the scope premises of the Theory Card are empty. The vague
  "well-behaved / satisfying the boundary conditions" is made precise as
  membership in the form domain (finite variational integral).

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements
import Proofs
