/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084).

  虚时基态投影.

  Imaginary-time evolution replaces oscillatory time propagation by exponential decay of
  excited-state amplitudes: evolving `∂Ψ/∂τ = -(Ĥ - V_ref) Ψ` and expanding in normalized
  eigenfunctions `Ĥ ψ_n = E_n ψ_n` gives `Ψ(τ) = ∑_n c_n e^{-(E_n - V_ref) τ} ψ_n`.  If
  `E_0 < E_1 ≤ E_2 ≤ ⋯`, `c_0 ≠ 0` and the initial state is normalizable, then
  `Ψ(τ) / ‖Ψ(τ)‖` approaches the ground state as `τ → ∞`, each excited amplitude relative to the
  ground amplitude decays as `e^{-(E_n - E_0) τ}`, changing `V_ref` changes normalization only,
  and for a degenerate ground level the limit is the projection onto the ground-state manifold.

  Model (`Definitions.lean`): a `ChemLean.ITSP.SpectralSystem` is a complex Hilbert space `H`
  with a normalized, mutually orthogonal family of eigenfunctions `ψ_n : ℕ → H` and the energy
  ladder `E_n` carried by the shared kernel record `ChemLean.Kernel.SpectralModel` (so `E_0 ≤ E_n`
  and the degenerate-ground predicate `isGroundLevel n` are the kernel's).  The initial state is
  given by its expansion coefficients `c_n`; "normalizable" means `∑_n ‖c_n‖² < ∞`.

  Card-facing results (`Statements.lean`):

  * `ChemLean.ITSP.ground_state_projection_limit` — primary theorem: for `E_0 < E_1 ≤ E_2 ≤ ⋯`,
    `c_0 ≠ 0` and normalizable `c`, `Ψ(τ)/‖Ψ(τ)‖ → (c_0/‖c_0‖) • ψ_0`, the ground state with
    the phase of the ground amplitude; `ground_state_projection_limit_of_orthonormal` is its
    unpacked form (raw ladder and raw orthonormal family) and
    `normalizedState_approaches_ground_state` its phase-free form (a unit ground eigenfunction);
  * `ChemLean.ITSP.imaginaryTimeState_solves_evolution` — the spectral expansion solves the
    evolution equation `∂Ψ/∂τ = -(Ĥ - V_ref) Ψ` for `τ > 0` (`imaginaryTimeState_zero`,
    `imaginaryTimeState_eq_expansion`, `amplitude_formula` and `eigenfunction_eigen` give the
    initial state, the expansion, the amplitudes and `Ĥ ψ_n = E_n ψ_n`);
  * `ChemLean.ITSP.excited_amplitude_ratio_formula`,
    `ChemLean.ITSP.excited_amplitude_ratio_tendsto_zero` — each excited amplitude relative to
    the ground amplitude is `(c_n/c_0) e^{-(E_n - E_0) τ}` and decays to zero;
  * `ChemLean.ITSP.reference_energy_rescales`, `ChemLean.ITSP.reference_energy_independence` —
    changing `V_ref` rescales `Ψ(τ)` by `e^{(V - V') τ}`: normalization only, not the normalized
    projection;
  * `ChemLean.ITSP.ground_manifold_projection_limit`,
    `ChemLean.ITSP.degenerate_ground_projection_limit` — for a degenerate ground level the limit
    is the normalized orthogonal projection of the initial state onto the ground-state manifold
    (`ground_manifold_projection_approaches_ground_state`: a unit ground eigenfunction).

  Concrete non-triviality checks (`Proofs/Examples.lean`, `Proofs/DynamicsChecks.lean`) take place
  on `ℓ²(ℕ; ℂ)` with the standard unit vectors as eigenfunctions: the theorems are instantiated on
  a nondegenerate, a twofold-degenerate and two bounded ladders, the diagonal Hamiltonian of a
  bounded ladder gives a concrete evolution equation with nonzero derivative, the orthogonal
  projection is computed, and counter-models show that the strict gap `E_0 < E_1` and a nonzero
  ground component are both necessary.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs
import Proofs.Examples
import Proofs.DynamicsChecks
