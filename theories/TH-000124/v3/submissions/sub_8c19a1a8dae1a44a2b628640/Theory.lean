/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Root module of the formalization artifact.

  Theory Card (statement_en): For equilibrium states with energies `E_i`
  and `β = (k_B T)⁻¹`, define `Z(β) = ∑_i exp(-β E_i)` and
  `p_i = exp(-β E_i)/Z` wherever Z and the required moments converge.
  Then
    `F = -k_B T ln Z`,
    `U = ⟨E⟩ = -∂_β ln Z`,
    `S = k_B(ln Z + β U) = -k_B ∑_i p_i ln p_i`,
    `C_V = (∂U/∂T)_{V,N} = Var(E)/(k_B T²) ≥ 0`.
  The canonical probabilities uniquely maximize Gibbs entropy subject to
  normalization and `∑_i p_i E_i = U`.

  The card's assumptions are:
  * fixed energy levels when differentiating — built in: every derivative
    holds `C.energy` fixed;
  * a stable equilibrium ensemble — the finite canonical ensemble is
    defined for every `β > 0`, and `Z` is positive;
  * no singular phase boundary unless derivatives are interpreted
    piecewise — vacuous in the finite model: `Z` is a finite sum of
    exponentials, smooth and positive for all `β`, so no piecewise
    interpretation is required.

  Module layout:
  * `Definitions` — the non-degenerate `Ensemble`, its bridge `toKernel`
    to the shared `ChemLean.Kernel.DiscreteEnsemble` (unit degeneracy),
    the β-parametrized partition function, probabilities, moments,
    entropy, free energy, temperature, and heat capacity.
  * `Proofs.Basic` — energy-variance algebra and nonnegativity; the
    β-derivatives of `Z`, of `∑ E_i exp(-β E_i)`, of `ln Z`, and of `U`;
    the chain rule to temperature giving `(∂U/∂T) = Var(E)/(k_B T²)`;
    the β²-form and nonnegativity of `C_V`; the free-energy identity.
  * `Proofs.Entropy` — `ln p_i = -β E_i - ln Z`, the entropy identities,
    the Gibbs/Kullback-Leibler inequality, and the unique maximum-entropy
    characterization.
  * `Statements` — the card-level theorems, including the bundled
    `canonical_response_identities`.
  * `Proofs.Examples` — concrete two- and three-level non-triviality
    witnesses (imported through `Proofs`).

  Reused kernel interface: `ChemLean.Kernel.StatMech.DiscreteEnsemble` with
  its `partitionFunction`, `prob`, `sum_prob_eq_one`, and
  `ensembleAverage`; the artifact proves the unit-degeneracy bridge
  `partitionAt_beta_eq_kernel`, `probAt_beta_eq_kernel`, and
  `meanEnergyAt_beta_eq_kernel`.  No local definition rewrites a kernel
  concept.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0,
  matching the task payload.  Imports are minimal: the kernel StatMech
  module, Mathlib's real logarithm/derivative modules, and the
  big-operators field module.  The umbrella `Mathlib` module is not
  imported.
-/
import Statements
