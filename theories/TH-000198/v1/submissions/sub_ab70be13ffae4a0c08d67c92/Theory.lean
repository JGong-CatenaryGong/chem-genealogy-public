import Definitions
import Statements
import Proofs

/-!
# Degenerate Stationary Perturbation Theory and Good States (TH-000198)

This artifact formalizes finite-dimensional degenerate Rayleigh–Schrödinger
perturbation theory over a complex Hilbert space.

* `DPT.exists_goodStateBasis` and `DPT.dpt_goodStateBasis`: for a Hermitian
  unperturbed operator with degenerate eigenspace `D` (`1 < dim D`) and a
  Hermitian perturbation `V`, the compressed operator `P V P` on `D` has an
  orthonormal eigenbasis of good states with real eigenvalues `v_a`.
* `DPT.first_order_projected_equation`: any differentiable eigenbranch with
  limit `ψ(0) ∈ D` satisfies `P V P ψ(0) = E'(0) ψ(0)`; thus the zeroth-order
  state is a good state rather than an arbitrary element of `D`.
* `DPT.analytic_branch_first_order`: an analytic eigenbranch starting at a
  good state `g_a` satisfies `E'(0) = v_a` and
  `E(λ) = E0 + λ v_a + O(λ²)`.
* `DPT.analytic_branch_second_order`: under the positive outside gap and
  distinct first-order shifts `v_a`, the second-order coefficient is
  `∑_m |⟨m|V|g_a⟩|² / (E0 - E_m)` over an orthonormal eigenbasis of `H0`
  outside `D`, with the `O(λ³)` remainder.
* `DPT.diagonal_expectation_witness` in `Proofs/Witness.lean`: a concrete
  two-dimensional example showing that diagonal expectation values in an
  arbitrary degenerate basis need not be the eigenvalues of `P V P`.

The analytic branch itself is an explicit hypothesis of the branch theorems
(Rellich's analytic perturbation theorem is not reproved internally); this is
recorded in `report.json`.  All statements are finite-dimensional and local
at `λ = 0`; no convergence for arbitrary `λ` is claimed.
-/
