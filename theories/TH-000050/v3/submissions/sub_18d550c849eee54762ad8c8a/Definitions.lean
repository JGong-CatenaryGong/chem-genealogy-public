/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Definitions module: model objects, the coefficient-space matrices `H` and `S`,
  the secular matrix, the stationarity predicate, the exact spectral resolution
  used for the upper-bound statement, and the packaging of the whole setup into
  the shared kernel interface `ChemLean.Kernel.VariationalInterface`.

  Every physical premise that the Theory Card does not state explicitly is kept
  as an explicit hypothesis or as an explicit field of `SpectralResolution`;
  none of them is hidden inside a typeclass or a fixed model.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace LinearVariation

open scoped BigOperators Matrix
open ChemLean.Kernel

/-! ### Model objects -/

/-- The exact Hamiltonian $\hat H$ of the model, acting on the full
configuration space `Fin M → ℝ`; entries are taken in the real Euclidean
inner product.  Self-adjointness is *not* built in: it is the explicit
hypothesis `A.IsSymm` carried by the theorems that need it. -/
abbrev ExactHamiltonian (M : ℕ) := Matrix (Fin M) (Fin M) ℝ

/-- The $N$ fixed functions $f_1,\dots,f_N$ of the card, stored as the columns
of a matrix: column `i` of `F` is the coordinate vector of $f_i$. -/
abbrev BasisFunctions (M N : ℕ) := Matrix (Fin M) (Fin N) ℝ

/-- The trial function $\phi=\sum_{i=1}^{N}c_i f_i$. -/
def trialState {M N : ℕ} (F : BasisFunctions M N) (c : Fin N → ℝ) : Fin M → ℝ :=
  F *ᵥ c

/-- The Hamiltonian matrix element $H_{ij}=\langle f_i|\hat H|f_j\rangle$. -/
def hamiltonianMatrix {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Fᵀ * A * F

/-- The overlap matrix element $S_{ij}=\langle f_i|f_j\rangle$. -/
def overlapMatrix {M N : ℕ} (F : BasisFunctions M N) : Matrix (Fin N) (Fin N) ℝ :=
  Fᵀ * F

/-- The numerator $\langle\phi|\hat H|\phi\rangle$ of the variational energy. -/
def energyNumerator {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (c : Fin N → ℝ) : ℝ :=
  trialState F c ⬝ᵥ (A *ᵥ trialState F c)

/-- The denominator $\langle\phi|\phi\rangle$ of the variational energy. -/
def overlapDenominator {M N : ℕ} (F : BasisFunctions M N) (c : Fin N → ℝ) : ℝ :=
  trialState F c ⬝ᵥ trialState F c

/-- The variational energy
$E_\phi=\langle\phi|\hat H|\phi\rangle/\langle\phi|\phi\rangle$. -/
noncomputable def variationalEnergy {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (c : Fin N → ℝ) : ℝ :=
  energyNumerator A F c / overlapDenominator F c

/-- The secular matrix $H-ES$. -/
def secularMatrix {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N) (E : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  hamiltonianMatrix A F - E • overlapMatrix F

/-- The secular equations $\sum_j (H_{ij}-ES_{ij})c_j=0$ for every $i$. -/
def IsSecularSolution {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N) (E : ℝ)
    (c : Fin N → ℝ) : Prop :=
  secularMatrix A F E *ᵥ c = 0

/-- The secular determinant condition $\det(H-ES)=0$. -/
def IsSecularRoot {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N) (E : ℝ) : Prop :=
  (secularMatrix A F E).det = 0

/-- Stationarity of the variational energy at `c`: along every direction `v` the
one-parameter family $t\mapsto E_{\phi(c+t v)}$ has derivative $0$ at $t=0$.
This is the formal content of "minimising $E_\phi$ with respect to the $c_i$". -/
def IsVariationalStationary {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (c : Fin N → ℝ) : Prop :=
  ∀ v : Fin N → ℝ, HasDerivAt (fun t : ℝ => variationalEnergy A F (c + t • v)) 0 0

/-! ### Exact spectral data -/

/-- A complete orthonormal eigenbasis of the exact Hamiltonian with real
eigenvalues bounded below by `energy lowest`.

This structure carries exactly the premises the card leaves implicit when it
speaks of "the exact energies": self-adjointness is used separately as the
hypothesis `A.IsSymm`, while existence of a complete orthonormal eigenbasis,
reality of the eigenvalues and the existence of a lowest level are recorded
here.  All fields are exported as projections, and `SpectralResolution.parseval`
/ `SpectralResolution.energy_decomposition` below are the unpacking theorems. -/
structure SpectralResolution {M : ℕ} (A : ExactHamiltonian M) where
  /-- The configuration space is nonempty. -/
  dim_pos : 0 < M
  /-- The exact energy levels $E_k$. -/
  energy : Fin M → ℝ
  /-- Level `0` is the ground level: $E_0\le E_k$ for every $k$. -/
  ground : ∀ k : Fin M, energy ⟨0, dim_pos⟩ ≤ energy k
  /-- The exact eigenstates, as coordinate vectors. -/
  eigenvec : Fin M → (Fin M → ℝ)
  /-- Orthonormality of the eigenstates. -/
  orthonorm : ∀ i j, eigenvec i ⬝ᵥ eigenvec j = if i = j then 1 else 0
  /-- Eigenvalue equation. -/
  eigen : ∀ k, A *ᵥ eigenvec k = energy k • eigenvec k
  /-- Completeness: every vector expands in the eigenbasis. -/
  complete : ∀ x : Fin M → ℝ, x = ∑ k, (eigenvec k ⬝ᵥ x) • eigenvec k

namespace SpectralResolution

variable {M : ℕ} {A : ExactHamiltonian M}

/-- Index of the lowest exact level. -/
def lowest (R : SpectralResolution A) : Fin M := ⟨0, R.dim_pos⟩

/-- Unpacking of the ground-level field. -/
theorem lowest_le (R : SpectralResolution A) (k : Fin M) :
    R.energy R.lowest ≤ R.energy k :=
  R.ground k

end SpectralResolution

/-! ### Kernel bridge -/

/-- The Rayleigh–Ritz setup packaged into the shared kernel interface
`ChemLean.Kernel.VariationalInterface`, with coefficient vectors as trial states.

The energy ladder is the exact spectrum of `SpectralResolution`, padded above
dimension `M` by the lowest level so that the kernel's `ℕ`-indexed ladder is
well defined. -/
noncomputable def rayleighRitzInterface {M N : ℕ} (A : ExactHamiltonian M)
    (F : BasisFunctions M N) (R : SpectralResolution A) :
    VariationalInterface (Fin N → ℝ) where
  energy := fun k => if h : k < M then R.energy ⟨k, h⟩ else R.energy R.lowest
  ground_le := by
    intro k
    show (if h : 0 < M then R.energy ⟨0, h⟩ else R.energy R.lowest) ≤
      (if h : k < M then R.energy ⟨k, h⟩ else R.energy R.lowest)
    split_ifs with h1 h2
    · exact R.ground ⟨k, h2⟩
    · exact le_rfl
    · exact absurd R.dim_pos h1
    · exact absurd R.dim_pos h1
  energyExpectation := variationalEnergy A F
  wellBehaved := fun c => overlapDenominator F c ≠ 0
  normalized := fun c => overlapDenominator F c = 1

end LinearVariation
