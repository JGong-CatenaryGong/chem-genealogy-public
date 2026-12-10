/-
  ChemLean — Weyl's inequality for Hermitian Hamiltonians (TH-000172).

  Hermitian哈密顿量的Weyl不等式.

  Let `H₀` and `H'` be Hermitian `N × N` matrices over `ℂ` (the same finite-dimensional
  complex Hilbert space, equipped with the orthonormal basis of `EuclideanSpace ℂ (Fin N)`),
  and let `E_1(H) ≤ E_2(H) ≤ ⋯ ≤ E_N(H)` be the eigenvalue list in increasing order,
  repeated according to algebraic multiplicity.  The artifact proves:

  * `ChemLean.WeylHerm.weyl_upper` — `E_p(H₀) + E_q(H') ≤ E_{p+q-1}(H₀+H')`
    whenever `1 ≤ p, q ≤ N` and `p + q ≤ N + 1`;
  * `ChemLean.WeylHerm.weyl_lower` — `E_{p+q-N}(H₀+H') ≤ E_p(H₀) + E_q(H')`
    whenever `1 ≤ p, q ≤ N` and `N + 1 ≤ p + q`;
  * `ChemLean.WeylHerm.weyl_ground`, `ChemLean.WeylHerm.weyl_top` — the endpoint bounds
    `E_1(H₀+H') ≥ E_1(H₀) + E_1(H')` and `E_N(H₀+H') ≤ E_N(H₀) + E_N(H')`;
  * `ChemLean.WeylHerm.weyl_psd` — if `H' ⪰ 0` (pointwise `⟨ψ|H'|ψ⟩ ≥ 0`) then
    `E_k(H₀+H') ≥ E_k(H₀)` for every `k`;
  * `ChemLean.WeylHerm.weyl_nsd` — if `H' ⪯ 0` then `E_k(H₀+H') ≤ E_k(H₀)` for every `k`;
  * `ChemLean.WeylHerm.weyl_norm` — `|E_k(H₀+H') - E_k(H₀)| ≤ max(|E_1(H')|, |E_N(H')|)`,
    the card's operator norm `‖H'‖_op`.

  No smallness of `H'`, no nondegeneracy and no perturbation series are assumed.  The
  proof uses the spectral theorem for Hermitian matrices (Mathlib), the Rayleigh form
  expanded in an eigenbasis, and dimension counting: on the intersection of the spans of
  the relevant eigenvector tails/heads the Rayleigh form is bounded by the corresponding
  sums of eigenvalues, and a counting lemma converts that subspace bound into an
  eigenvalue bound.

  The non-triviality checks are `ChemLean.WeylHerm.OneDim.psd_witness_ineq` (a concrete
  one-dimensional instance with values `0 ≤ 1`) and
  `ChemLean.WeylHerm.OneDim.nsd_counterexample` (the monotonicity conclusion fails for a
  negative perturbation, so the semidefiniteness hypothesis is not vacuous).

  The ordered spectrum is also exposed as the shared kernel interface
  `ChemLean.Kernel.SpectralModel` via `ChemLean.WeylHerm.spectralModel`, with the Hartree
  convention `ChemLean.WeylHerm.energyConvention`.

  Theory Card: TH-000172 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs
