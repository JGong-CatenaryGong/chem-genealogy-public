import Definitions
import Statements
import Proofs

/-!
# Spin-One-Half Algebra and Pauli Matrix Representation (TH-000196)

This artifact formalizes the intrinsic two-dimensional spin-one-half
representation on `C^2`:

* Pauli matrices satisfy `[sigma_i, sigma_j] = 2 i epsilon_{ijk} sigma_k`
  and `{sigma_i, sigma_j} = 2 delta_{ij} I` (`SPINHALF.sigma_commutator`,
  `SPINHALF.sigma_anticommutator`).
* Spin operators `S_i = hbar sigma_i / 2` satisfy
  `[S_i, S_j] = i hbar epsilon_{ijk} S_k` and
  `S^2 = (3 hbar^2 / 4) I` (`SPINHALF.spin_commutator`,
  `SPINHALF.spin_casimir`).
* For every real unit vector `n`, `(n · sigma)^2 = I`,
  `Tr(n · sigma) = 0`, and `n · S` has eigenvalues `+ hbar / 2` and
  `- hbar / 2` (`SPINHALF.nDotSigma_sq`, `SPINHALF.nDotSigma_trace`,
  `SPINHALF.nDotSpin_eigenvalues`).
* `S_z` has two one-dimensional eigenspaces spanned by the spin-up and
  spin-down basis vectors (`SPINHALF.spinZ_eigenspace_up`,
  `SPINHALF.spinZ_eigenspace_down`, and their `finrank = 1` theorems).
* The Pauli matrices together with the identity span all `2 × 2` complex
  matrices (`SPINHALF.matrix_eq_pauli_expansion`).

The bundled main theorem is `SPINHALF.spin_half`.  The formalization is
limited to the intrinsic spin-one-half representation and makes no claim about
integer orbital angular momentum, multi-electron antisymmetry, or a spin-orbit
Hamiltonian.
-/
