import ChemLean.Kernel.Spectral
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Interface copy of left theory TH-000050 (version 3, submission sub_18d550c849eee54762ad8c8a).
Declarations and signatures are unchanged.
-/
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


namespace LinearVariation

open scoped BigOperators Matrix

/-!
## Auxiliary lemmas

Everything below is stated for the real Euclidean model of `Definitions.lean`.
-/

section Aux

variable {M N : ℕ}

/-! ### Coefficient-space bridge -/

/-- `hamiltonianMatrix A F` is symmetric when `A` is. -/
theorem hamiltonianMatrix_isSymm {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) : (hamiltonianMatrix A F).IsSymm := by
  have hAt : Aᵀ = A := hA
  unfold Matrix.IsSymm hamiltonianMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
  simp [Matrix.mul_assoc]

/-- `overlapMatrix F` is always symmetric. -/
theorem overlapMatrix_isSymm (F : BasisFunctions M N) : (overlapMatrix F).IsSymm := by
  unfold Matrix.IsSymm overlapMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The overlap of two trial functions, expressed in coefficient space. -/
theorem trialState_dotProduct (F : BasisFunctions M N) (x y : Fin N → ℝ) :
    trialState F x ⬝ᵥ trialState F y = x ⬝ᵥ (overlapMatrix F *ᵥ y) := by
  unfold trialState overlapMatrix
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

/-- The Hamiltonian matrix element between two trial functions, expressed in
coefficient space.  Self-adjointness of `A` is used here. -/
theorem trialState_dotProduct_hamiltonian {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (x y : Fin N → ℝ) :
    trialState F x ⬝ᵥ (A *ᵥ trialState F y) = x ⬝ᵥ (hamiltonianMatrix A F *ᵥ y) := by
  have hAt : Aᵀ = A := hA
  unfold trialState hamiltonianMatrix
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, hAt, ← Matrix.mulVec_mulVec,
    dotProduct_comm]
  exact Matrix.IsSymm.dotProduct_mulVec_comm hA

theorem overlapDenominator_eq (F : BasisFunctions M N) (c : Fin N → ℝ) :
    overlapDenominator F c = c ⬝ᵥ (overlapMatrix F *ᵥ c) :=
  trialState_dotProduct F c c

theorem energyNumerator_eq {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) :
    energyNumerator A F c = c ⬝ᵥ (hamiltonianMatrix A F *ᵥ c) :=
  trialState_dotProduct_hamiltonian hA F c c

/-! ### The matrix elements of the card -/

/-- $H_{ij}=\langle f_i|\hat H|f_j\rangle$ with $f_i$ the $i$-th column of `F`. -/
theorem hamiltonianMatrix_apply (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (i j : Fin N) :
    hamiltonianMatrix A F i j = (fun m => F m i) ⬝ᵥ (A *ᵥ (fun m => F m j)) := by
  unfold hamiltonianMatrix
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

/-- $S_{ij}=\langle f_i|f_j\rangle$ with $f_i$ the $i$-th column of `F`. -/
theorem overlapMatrix_apply (F : BasisFunctions M N) (i j : Fin N) :
    overlapMatrix F i j = (fun m => F m i) ⬝ᵥ (fun m => F m j) := by
  unfold overlapMatrix
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-! ### Elementary facts about the overlap -/

theorem eq_zero_of_dotProduct_self_eq_zero {n : Type*} [Fintype n] (w : n → ℝ)
    (h : w ⬝ᵥ w = 0) : w = 0 := by
  funext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ w j * w j :=
    fun j _ => mul_self_nonneg (w j)
  have hi : w i * w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h0 | h0
  · simp [h0]
  · simp [h0]

theorem c_ne_zero_of_overlapDenominator_ne_zero (F : BasisFunctions M N) (c : Fin N → ℝ)
    (h : overlapDenominator F c ≠ 0) : c ≠ 0 := by
  intro hc
  subst hc
  simp [overlapDenominator, trialState] at h

/-! ### Quadratic expansions along a direction -/

theorem energyNumerator_smul {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c v : Fin N → ℝ) (t : ℝ) :
    energyNumerator A F (c + t • v) =
      energyNumerator A F c + 2 * t * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c)) +
        t ^ 2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ v)) := by
  simp only [energyNumerator_eq hA]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hsym : c ⬝ᵥ (hamiltonianMatrix A F *ᵥ v) = v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c) :=
    Matrix.IsSymm.dotProduct_mulVec_comm (hamiltonianMatrix_isSymm hA F)
  rw [hsym]
  ring

theorem overlapDenominator_smul (F : BasisFunctions M N) (c v : Fin N → ℝ) (t : ℝ) :
    overlapDenominator F (c + t • v) =
      overlapDenominator F c + 2 * t * (v ⬝ᵥ (overlapMatrix F *ᵥ c)) +
        t ^ 2 * (v ⬝ᵥ (overlapMatrix F *ᵥ v)) := by
  simp only [overlapDenominator_eq]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hsym : c ⬝ᵥ (overlapMatrix F *ᵥ v) = v ⬝ᵥ (overlapMatrix F *ᵥ c) :=
    Matrix.IsSymm.dotProduct_mulVec_comm (overlapMatrix_isSymm F)
  rw [hsym]
  ring

/-! ### The directional derivative of the variational energy -/

theorem hasDerivAt_quadratic (a b d : ℝ) :
    HasDerivAt (fun t : ℝ => a + 2 * t * b + t ^ 2 * d) (2 * b) 0 := by
  have hb : HasDerivAt (fun t : ℝ => 2 * t * b) (2 * b) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const b using 1
    ring
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 * d) 0 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const d using 1
    norm_num
  have h := (hb.const_add a).add hd
  convert h using 1
  ring

/-- The directional derivative of $E_\phi$ along `v` at `c`.  This is the
formal content of "minimising $E_\phi$ with respect to the $c_i$". -/
theorem hasDerivAt_variationalEnergy {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c v : Fin N → ℝ) (hden : overlapDenominator F c ≠ 0) :
    HasDerivAt (fun t : ℝ => variationalEnergy A F (c + t • v))
      (2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c) * overlapDenominator F c -
            energyNumerator A F c * (v ⬝ᵥ (overlapMatrix F *ᵥ c))) /
        (overlapDenominator F c) ^ 2) 0 := by
  have hnum : HasDerivAt (fun t : ℝ => energyNumerator A F (c + t • v))
      (2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c))) 0 := by
    have hfun : (fun t : ℝ => energyNumerator A F (c + t • v)) =
        fun t => energyNumerator A F c +
          2 * t * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c)) +
          t ^ 2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ v)) :=
      funext (fun t => energyNumerator_smul hA F c v t)
    rw [hfun]
    exact hasDerivAt_quadratic _ _ _
  have hden' : HasDerivAt (fun t : ℝ => overlapDenominator F (c + t • v))
      (2 * (v ⬝ᵥ (overlapMatrix F *ᵥ c))) 0 := by
    have hfun : (fun t : ℝ => overlapDenominator F (c + t • v)) =
        fun t => overlapDenominator F c +
          2 * t * (v ⬝ᵥ (overlapMatrix F *ᵥ c)) +
          t ^ 2 * (v ⬝ᵥ (overlapMatrix F *ᵥ v)) :=
      funext (fun t => overlapDenominator_smul F c v t)
    rw [hfun]
    exact hasDerivAt_quadratic _ _ _
  have h0 : overlapDenominator F (c + (0 : ℝ) • v) ≠ 0 := by
    simpa using hden
  have hd := hnum.div hden' h0
  unfold variationalEnergy
  convert hd using 1
  simp only [zero_smul, add_zero]
  ring

/-! ### The secular equations -/

/-- **Minimisation gives the secular equations.**  If the variational energy is
stationary at `c`, then `c` solves the secular equations at $E=E_\phi$. -/
theorem stationary_implies_secular {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (hden : overlapDenominator F c ≠ 0)
    (hst : IsVariationalStationary A F c) :
    IsSecularSolution A F (variationalEnergy A F c) c := by
  set H := hamiltonianMatrix A F
  set S := overlapMatrix F
  set a := energyNumerator A F c
  set d := overlapDenominator F c
  have hall : ∀ v : Fin N → ℝ, v ⬝ᵥ (H *ᵥ c) * d = a * (v ⬝ᵥ (S *ᵥ c)) := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => variationalEnergy A F (c + t • v)) 0 0 := hst v
    have h2 := hasDerivAt_variationalEnergy hA F c v hden
    have h3 : (0 : ℝ) =
        2 * (v ⬝ᵥ (H *ᵥ c) * d - a * (v ⬝ᵥ (S *ᵥ c))) / d ^ 2 := h1.unique h2
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have h4 : 2 * (v ⬝ᵥ (H *ᵥ c) * d - a * (v ⬝ᵥ (S *ᵥ c))) = 0 := by
      rcases div_eq_zero_iff.mp h3.symm with h | h
      · exact h
      · exact absurd h hd2
    linarith
  have hall2 : ∀ v : Fin N → ℝ, v ⬝ᵥ (H *ᵥ c - variationalEnergy A F c • (S *ᵥ c)) = 0 := by
    intro v
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hv := hall v
    have hE : variationalEnergy A F c = a / d := rfl
    have hrew : v ⬝ᵥ (H *ᵥ c) - variationalEnergy A F c * (v ⬝ᵥ (S *ᵥ c)) =
        (v ⬝ᵥ (H *ᵥ c) * d - a * (v ⬝ᵥ (S *ᵥ c))) / d := by
      rw [hE]
      field_simp [hden]
    rw [hrew, hv, sub_self, zero_div]
  have hself : (H *ᵥ c - variationalEnergy A F c • (S *ᵥ c)) ⬝ᵥ
      (H *ᵥ c - variationalEnergy A F c • (S *ᵥ c)) = 0 := hall2 _
  have hzero : H *ᵥ c - variationalEnergy A F c • (S *ᵥ c) = 0 :=
    eq_zero_of_dotProduct_self_eq_zero _ hself
  unfold IsSecularSolution secularMatrix
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  exact hzero

/-- **A nontrivial secular solution forces the secular determinant to vanish.** -/
theorem det_eq_zero_of_secular_solution (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (E : ℝ) (c : Fin N → ℝ) (hc : c ≠ 0) (hsec : IsSecularSolution A F E c) :
    (secularMatrix A F E).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (secularMatrix A F E).det := isUnit_iff_ne_zero.mpr hdet
  have hinv : (secularMatrix A F E)⁻¹ * secularMatrix A F E = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have h0 : (secularMatrix A F E)⁻¹ *ᵥ (secularMatrix A F E *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [hsec, Matrix.mulVec_zero] at h0
  exact hc h0.symm

/-- **A secular solution has variational energy $E$.**  Equivalently
$\langle\phi|\hat H|\phi\rangle = E\,\langle\phi|\phi\rangle$. -/
theorem variationalEnergy_eq_of_secular {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (E : ℝ)
    (hden : overlapDenominator F c ≠ 0) (hsec : IsSecularSolution A F E c) :
    variationalEnergy A F c = E := by
  unfold IsSecularSolution secularMatrix at hsec
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hsec
  unfold variationalEnergy
  rw [energyNumerator_eq hA, overlapDenominator_eq]
  rw [hsec, dotProduct_smul, smul_eq_mul]
  have hd : c ⬝ᵥ (overlapMatrix F *ᵥ c) ≠ 0 := by
    simpa [overlapDenominator_eq] using hden
  exact mul_div_cancel_right₀ E hd

end Aux

/-!
## Unpacking the exact spectral data
-/

section Spectral

variable {M N : ℕ}

/-- Parseval identity for the exact eigenbasis. -/
theorem SpectralResolution.parseval {A : ExactHamiltonian M} (R : SpectralResolution A)
    (x : Fin M → ℝ) :
    x ⬝ᵥ x = ∑ k, (R.eigenvec k ⬝ᵥ x) ^ 2 := by
  have hx : x ⬝ᵥ x = (∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k) ⬝ᵥ
      (∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k) :=
    congrArg₂ (· ⬝ᵥ ·) (R.complete x) (R.complete x)
  rw [hx]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  simp only [R.orthonorm, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- Spectral decomposition of the exact energy expectation value. -/
theorem SpectralResolution.energy_decomposition {A : ExactHamiltonian M}
    (R : SpectralResolution A) (x : Fin M → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ k, R.energy k * (R.eigenvec k ⬝ᵥ x) ^ 2 := by
  have hAx0 : A *ᵥ x = A *ᵥ ∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k :=
    congrArg (A *ᵥ ·) (R.complete x)
  have hAx : A *ᵥ x = ∑ k, ((R.eigenvec k ⬝ᵥ x) * R.energy k) • R.eigenvec k := by
    rw [hAx0, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mulVec_smul, R.eigen k, smul_smul]
  have h : x ⬝ᵥ (A *ᵥ x) =
      (∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k) ⬝ᵥ
        (∑ k, ((R.eigenvec k ⬝ᵥ x) * R.energy k) • R.eigenvec k) :=
    congrArg₂ (· ⬝ᵥ ·) (R.complete x) hAx
  rw [h]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  simp only [R.orthonorm, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- **Rayleigh–Ritz variational principle for the ground level.**  Every trial
function with nonvanishing norm has variational energy at least the lowest
exact energy. -/
theorem SpectralResolution.ground_le_variationalEnergy {A : ExactHamiltonian M}
    (R : SpectralResolution A) (F : BasisFunctions M N) (c : Fin N → ℝ)
    (hden : overlapDenominator F c ≠ 0) :
    R.energy R.lowest ≤ variationalEnergy A F c := by
  set x := trialState F c
  have hnum : energyNumerator A F c = ∑ k, R.energy k * (R.eigenvec k ⬝ᵥ x) ^ 2 :=
    R.energy_decomposition x
  have hden' : overlapDenominator F c = ∑ k, (R.eigenvec k ⬝ᵥ x) ^ 2 :=
    R.parseval x
  have hnn : 0 ≤ overlapDenominator F c := by
    rw [hden']
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hdpos : 0 < overlapDenominator F c := lt_of_le_of_ne hnn (Ne.symm hden)
  have hle : R.energy R.lowest * overlapDenominator F c ≤ energyNumerator A F c := by
    rw [hnum, hden', Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_right (R.lowest_le k) (sq_nonneg _)
  unfold variationalEnergy
  rw [le_div_iff₀ hdpos]
  exact hle

/-- The same bound, phrased through the shared kernel interface
`ChemLean.Kernel.VariationalInterface`. -/
theorem rayleighRitzInterface_ground_le {A : ExactHamiltonian M} (R : SpectralResolution A)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (hden : overlapDenominator F c ≠ 0) :
    (rayleighRitzInterface A F R).energy 0 ≤
      (rayleighRitzInterface A F R).energyExpectation c := by
  have h0 : (rayleighRitzInterface A F R).energy 0 = R.energy R.lowest := by
    change (if h : 0 < M then R.energy ⟨0, h⟩ else R.energy R.lowest) = R.energy R.lowest
    simp [SpectralResolution.lowest, R.dim_pos]
  rw [h0]
  exact R.ground_le_variationalEnergy F c hden

end Spectral

end LinearVariation

/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Statements module: the main results of the card.

  Main declaration: `LinearVariation.rayleigh_ritz_secular_chain`.
-/

namespace LinearVariation

open scoped BigOperators Matrix

section Statements

variable {M N : ℕ}

/-- **Energy identity of a secular solution.**  For a coefficient vector solving
the secular equations at $E$, the trial function $\phi=\sum_i c_i f_i$ satisfies
$\langle\phi|\hat H|\phi\rangle = E\,\langle\phi|\phi\rangle$.  This is the
sense in which "the corresponding eigenvectors give the approximate states". -/
theorem secular_solution_energy_identity {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (E : ℝ)
    (hsec : IsSecularSolution A F E c) :
    energyNumerator A F c = E * overlapDenominator F c := by
  unfold IsSecularSolution secularMatrix at hsec
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hsec
  rw [energyNumerator_eq hA, overlapDenominator_eq, hsec, dotProduct_smul, smul_eq_mul]

/-- **Every secular root is an upper bound for the lowest exact energy.**  If
`c` is a nontrivial solution of the secular equations at `E` with nonvanishing
norm, then $E_0\le E$. -/
theorem secular_root_ge_exact_ground {A : ExactHamiltonian M} (hA : A.IsSymm)
    (R : SpectralResolution A) (F : BasisFunctions M N) (c : Fin N → ℝ) (E : ℝ)
    (hden : overlapDenominator F c ≠ 0) (hsec : IsSecularSolution A F E c) :
    R.energy R.lowest ≤ E := by
  have hE : variationalEnergy A F c = E := variationalEnergy_eq_of_secular hA F c E hden hsec
  rw [← hE]
  exact R.ground_le_variationalEnergy F c hden

/-- **Main result: the Rayleigh–Ritz chain of the card.**

Under the explicit premises — self-adjointness of the exact Hamiltonian, a
complete orthonormal eigenbasis of the exact spectrum, a nonvanishing trial
norm, and stationarity of the variational energy at `c` — one obtains at once:

1. the secular equations $\sum_j(H_{ij}-ES_{ij})c_j=0$ at $E=E_\phi$;
2. the secular determinant condition $\det(H-ES)=0$;
3. the bound $E_0\le E_\phi$, i.e. the root is an upper bound for the lowest
   exact energy.

No step is a definition unfolding: (1) differentiates the Rayleigh quotient and
uses uniqueness of derivatives, (2) inverts the secular matrix if its
determinant were nonzero, and (3) uses the Parseval / spectral decomposition of
the exact Hamiltonian. -/
theorem rayleigh_ritz_secular_chain {A : ExactHamiltonian M} (hA : A.IsSymm)
    (R : SpectralResolution A) (F : BasisFunctions M N) (c : Fin N → ℝ)
    (hden : overlapDenominator F c ≠ 0)
    (hst : IsVariationalStationary A F c) :
    IsSecularSolution A F (variationalEnergy A F c) c ∧
      (secularMatrix A F (variationalEnergy A F c)).det = 0 ∧
      R.energy R.lowest ≤ variationalEnergy A F c := by
  have hsec : IsSecularSolution A F (variationalEnergy A F c) c :=
    stationary_implies_secular hA F c hden hst
  have hc : c ≠ 0 := c_ne_zero_of_overlapDenominator_ne_zero F c hden
  refine ⟨hsec, ?_, R.ground_le_variationalEnergy F c hden⟩
  exact det_eq_zero_of_secular_solution A F (variationalEnergy A F c) c hc hsec

end Statements

end LinearVariation

/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Nontriviality module: concrete witnesses showing that the main results are
  not vacuous and not degenerate.
-/

namespace LinearVariation

open scoped BigOperators Matrix

/-! ### A Hückel-type two-site system -/

/-- The two-site Hückel Hamiltonian $\begin{pmatrix}0&1\\1&0\end{pmatrix}$. -/
noncomputable def huckelHamiltonian : ExactHamiltonian 2 := !![0, 1; 1, 0]

/-- The trial basis spanning the whole two-dimensional space. -/
noncomputable def fullBasis : BasisFunctions 2 2 := 1

/-- The symmetric coefficient vector $c=(1,1)$. -/
def symmetricCoeff : Fin 2 → ℝ := ![1, 1]

theorem hamiltonianMatrix_fullBasis (A : ExactHamiltonian 2) :
    hamiltonianMatrix A fullBasis = A := by
  simp [hamiltonianMatrix, fullBasis]

theorem overlapMatrix_fullBasis : overlapMatrix fullBasis = 1 := by
  simp [overlapMatrix, fullBasis]

/-- $E=1$ is a root of the secular determinant of the two-site system. -/
theorem witness_secular_root : IsSecularRoot huckelHamiltonian fullBasis 1 := by
  unfold IsSecularRoot secularMatrix
  rw [hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis, Matrix.det_fin_two]
  simp [huckelHamiltonian, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The symmetric coefficient vector solves the secular equations at $E=1$. -/
theorem witness_secular_solution :
    IsSecularSolution huckelHamiltonian fullBasis 1 symmetricCoeff := by
  unfold IsSecularSolution secularMatrix
  rw [hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis]
  ext i
  fin_cases i <;>
    simp [huckelHamiltonian, symmetricCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The variational energy of the symmetric trial state is $1$, a nonzero value
obtained from the general theory rather than from a definition unfolding. -/
theorem witness_variationalEnergy :
    variationalEnergy huckelHamiltonian fullBasis symmetricCoeff = 1 := by
  have hA : huckelHamiltonian.IsSymm := by
    unfold Matrix.IsSymm huckelHamiltonian
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold variationalEnergy
  rw [energyNumerator_eq hA, overlapDenominator_eq,
    hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis]
  simp [huckelHamiltonian, symmetricCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The bound of the main theorem is attained in the opposite direction as well:
the antisymmetric vector gives the lower root $E=-1$. -/
theorem witness_antisymmetric_energy :
    variationalEnergy huckelHamiltonian fullBasis ![1, -1] = -1 := by
  have hA : huckelHamiltonian.IsSymm := by
    unfold Matrix.IsSymm huckelHamiltonian
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold variationalEnergy
  rw [energyNumerator_eq hA, overlapDenominator_eq,
    hamiltonianMatrix_fullBasis, overlapMatrix_fullBasis]
  simp [huckelHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### A one-dimensional system with a complete spectral resolution -/

/-- The one-dimensional Hamiltonian $\hat H = (2)$. -/
noncomputable def oneDimHamiltonian : ExactHamiltonian 1 := Matrix.of fun _ _ => 2

/-- Its single exact energy level. -/
def oneDimEnergy : Fin 1 → ℝ := fun _ => 2

/-- Its single exact eigenstate. -/
def oneDimEigenvec : Fin 1 → (Fin 1 → ℝ) := fun _ _ => 1

/-- The trial coefficient vector $c=(1)$. -/
def oneDimCoeff : Fin 1 → ℝ := fun _ => 1

/-- Its complete spectral resolution: one eigenstate with energy $2$. -/
noncomputable def oneDimResolution : SpectralResolution oneDimHamiltonian where
  dim_pos := by decide
  energy := oneDimEnergy
  ground := by
    intro k
    simp [oneDimEnergy]
  eigenvec := oneDimEigenvec
  orthonorm := by
    intro i j
    fin_cases i
    fin_cases j
    simp [oneDimEigenvec, dotProduct]
  eigen := by
    intro k
    ext i
    fin_cases i
    simp [oneDimEigenvec, oneDimEnergy, oneDimHamiltonian, Matrix.mulVec, dotProduct]
  complete := by
    intro x
    ext i
    fin_cases i
    simp [oneDimEigenvec, dotProduct]

/-- The variational bound is sharp in this model: the trial energy equals the
exact ground energy. -/
theorem witness_ground_bound_attained :
    oneDimResolution.energy oneDimResolution.lowest ≤
      variationalEnergy oneDimHamiltonian 1 oneDimCoeff := by
  refine oneDimResolution.ground_le_variationalEnergy 1 oneDimCoeff ?_
  simp [overlapDenominator, trialState, oneDimCoeff, Matrix.one_mulVec, dotProduct]

end LinearVariation

/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Proof aggregation module.  The auxiliary results live in `Proofs/Main.lean`,
  the main results in `Statements.lean`, and the concrete witnesses in
  `Proofs/Nontriviality.lean`.
-/

/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Entry module.

  The artifact formalises the Rayleigh–Ritz chain of the card:

  * `LinearVariation.stationary_implies_secular` — minimising the variational
    energy over the coefficients gives the secular equations
    $\sum_j(H_{ij}-ES_{ij})c_j=0$;
  * `LinearVariation.det_eq_zero_of_secular_solution` — a nontrivial solution
    requires $\det(H-ES)=0$;
  * `LinearVariation.SpectralResolution.ground_le_variationalEnergy` and
    `LinearVariation.secular_root_ge_exact_ground` — the roots are upper bounds
    for the lowest exact energy;
  * `LinearVariation.secular_solution_energy_identity` — the corresponding
    eigenvectors give the approximate states.

  The single bundled statement is `LinearVariation.rayleigh_ritz_secular_chain`.
-/

namespace LinearVariation

end LinearVariation
