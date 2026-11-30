/-
  Theory TH-000049 — Variational Theorem (变分定理)
  Definitions module.

  Reported statement (Theory Card, statement_en):
  For any normalized, well-behaved trial function $\varphi$ satisfying the
  boundary conditions of the problem, the variational integral
  $$E_{\varphi} = \langle \varphi | \hat{H} | \varphi \rangle
      = \int \varphi^{*} \hat{H} \varphi \, d\tau$$
  obeys $E_{\varphi} \ge E_{0}$, where $E_{0}$ is the true ground-state
  energy; equality holds if and only if $\varphi$ is the exact ground-state
  eigenfunction. The proof expands $\varphi$ in the complete set of
  eigenfunctions of $\hat{H}$ and uses $E_n \ge E_0$ for all $n$.

  Formalization model:
  * The Hamiltonian is represented by its spectral data: a complete
    orthonormal eigenbasis (a `HilbertBasis` of the Hilbert space) and a real
    eigenvalue sequence $\varepsilon_n$ with
    $\varepsilon_0 \le \varepsilon_n$ for all $n$ (the ground-state energy is
    the bottom of the spectrum).
  * The variational integral is the spectral sum
    $E_{\varphi} = \sum_n |c_n|^2 \varepsilon_n$ with
    $c_n = \langle \psi_n | \varphi \rangle$.
  * "Well-behaved / satisfying the boundary conditions" is made precise as
    membership in the form domain: the spectral sum converges (finite
    expectation).

  The Theory Card declares no formal premises. Its proof, however, uses the
  expansion of the trial function in a complete set of eigenfunctions of the
  Hamiltonian together with $E_n \ge E_0$; the structure below records
  exactly that spectral data as explicit fields, and `IsWellBehaved` records
  the "well-behaved / boundary conditions" clause as an explicit hypothesis.
  These modeling decisions are documented in report.json (`premise_gaps`);
  no physical bridge premise is invented.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib

open scoped InnerProductSpace ENNReal

namespace Variational

/-- Spectral model of a Hamiltonian: a complete orthonormal eigenbasis and a
real eigenvalue sequence $\varepsilon_n$ whose bottom is the ground-state
energy, $\varepsilon_0 \le \varepsilon_n$ for all $n$. -/
structure SpectralHamiltonian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] where
  /-- The complete orthonormal basis of eigenfunctions $\psi_n$. -/
  basis : HilbertBasis ℕ ℂ E
  /-- The eigenvalue sequence $\varepsilon_n$. -/
  energy : ℕ → ℝ
  /-- $\varepsilon_0$ is the ground-state energy: it is a lower bound for the
  whole spectrum. -/
  ground_le : ∀ n, energy 0 ≤ energy n

namespace SpectralHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The expansion coefficient $c_n = \langle \psi_n | \varphi \rangle$ of the
trial state $\varphi$ in the eigenbasis. -/
noncomputable def coeff (H : SpectralHamiltonian E) (φ : E) (n : ℕ) : ℂ :=
  H.basis.repr φ n

/-- The variational integral (energy expectation) of the trial state
$\varphi$:
$$E_{\varphi} = \sum_{n} |c_n|^2 \varepsilon_n.$$ -/
noncomputable def energyExpectation (H : SpectralHamiltonian E) (φ : E) : ℝ :=
  ∑' n, ‖H.coeff φ n‖ ^ 2 * H.energy n

/-- A trial state is *well-behaved* (admissible for the variational integral)
when the spectral sum converges: $\varphi$ lies in the form domain of
$\hat{H}$. This makes precise the "well-behaved, satisfying the boundary
conditions of the problem" part of the reported statement. -/
def IsWellBehaved (H : SpectralHamiltonian E) (φ : E) : Prop :=
  Summable fun n => ‖H.coeff φ n‖ ^ 2 * H.energy n

/-- $\varphi$ is a ground-state eigenfunction of $\hat{H}$: every
excited-state component vanishes, i.e. $\varphi$ lies in the eigenspace of
the ground-state energy $\varepsilon_0$. In the non-degenerate case this
means $\varphi$ is the exact ground-state eigenfunction. -/
def IsGroundStateEigenfunction (H : SpectralHamiltonian E) (φ : E) : Prop :=
  ∀ n, H.energy n ≠ H.energy 0 → H.coeff φ n = 0

end SpectralHamiltonian

end Variational
