import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# NO — Natural orbitals and optimal rank-k truncation

Finite-dimensional real model of a two-electron wavefunction in an orthonormal
single-particle basis: the orbital space is `Orb n = EuclideanSpace ℝ (Fin n)`
with standard orthonormal basis `orbBasis n`.  A coefficient operator
`C : CoeffOp n := Orb n →ₗ[ℝ] Orb n` encodes the wavefunction coefficient matrix
in the product basis `b_i ⊗ b_j`, and we use:

* `hsSq T = ∑ᵢ ‖T (bᵢ)‖²` — squared Hilbert–Schmidt (Frobenius) norm of an
  operator;
* `diagOp c` — diagonal operator `bᵢ ↦ cᵢ • bᵢ`, the natural principal
  expansion `Ψ = ∑ᵢ cᵢ φᵢ ⊗ φᵢ` in its natural-orbital basis;
* `rdmOp C = 2 • (C ∘ C^*)` — the one-particle reduced density operator
  (in the product basis this is `2 C Cᵀ`);
* `natOcc c i = 2 * cᵢ²` — natural-orbital occupation numbers of the diagonal
  expansion;
* `truncOp k c`, `truncNormSq k c`, `normalizedTrunc k c` — rank-`k`
  truncation keeping `i < k`, its squared norm, and the renormalised state;
* `OrderedWeights c := ∀ i j, i ≤ j → cⱼ² ≤ cᵢ²` — the principal expansion
  lists orbitals in nonincreasing order of weights;
* `RankLe X k := finrank (range X) ≤ k` — "at most `k` product configurations".

All spaces are real; complex wavefunctions are handled by the real/imaginary
coefficient matrix in the card's complex model and are not modelled here.
-/

namespace NO

open scoped BigOperators
open Module

/-- Orbital space `ℝⁿ` with the Euclidean inner product. -/
abbrev Orb (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Standard orthonormal single-particle basis. -/
noncomputable def orbBasis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Orb n) :=
  EuclideanSpace.basisFun (Fin n) ℝ

/-- Coefficient operators (matrices) of two-electron wavefunctions in an
orthonormal product basis. -/
abbrev CoeffOp (n : ℕ) := Orb n →ₗ[ℝ] Orb n

/-- Diagonal principal-expansion operator `C bᵢ = cᵢ • bᵢ`. -/
noncomputable def diagOp {n : ℕ} (c : Fin n → ℝ) : CoeffOp n :=
  ∑ i : Fin n, LinearMap.smulRight (EuclideanSpace.projₗ (𝕜 := ℝ) i)
    (c i • orbBasis n i)

/-- Squared Hilbert–Schmidt / Frobenius norm `∑ᵢ ‖T (bᵢ)‖²`. -/
noncomputable def hsSq {n : ℕ} (T : CoeffOp n) : ℝ :=
  ∑ i : Fin n, ‖T (orbBasis n i)‖ ^ 2

/-- Hilbert–Schmidt inner product `∑ᵢ ⟪A bᵢ, B bᵢ⟫`. -/
noncomputable def hsInner {n : ℕ} (A B : CoeffOp n) : ℝ :=
  ∑ i : Fin n, inner ℝ (A (orbBasis n i)) (B (orbBasis n i))

/-- One-particle reduced density operator `γ = 2 • (C ∘ C^*)` of the
two-electron wavefunction with coefficient operator `C`. -/
noncomputable def rdmOp {n : ℕ} (C : CoeffOp n) : CoeffOp n :=
  (2 : ℝ) • C.comp (LinearMap.adjoint C)

/-- Natural-orbital occupation numbers `nᵢ = 2 cᵢ²` of the diagonal expansion. -/
def natOcc {n : ℕ} (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 2 * c i ^ 2

/-- Rank-`k` truncation of the principal expansion: keep indices `i < k`,
drop the rest (unnormalised). -/
noncomputable def truncOp {n : ℕ} (k : ℕ) (c : Fin n → ℝ) : CoeffOp n :=
  diagOp (fun i => if (i : ℕ) < k then c i else 0)

/-- Squared norm of the unnormalised truncation `∑_{i<k} cᵢ²`. -/
def truncNormSq {n : ℕ} (k : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then c i ^ 2 else 0

/-- Squared norm of the discarded tail `∑_{i≥k} cᵢ²`. -/
def tailWeightSq {n : ℕ} (k : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < k then 0 else c i ^ 2

/-- Renormalised truncation `Ψ_k = N_k^{-1} ∑_{i<k} cᵢ φᵢ ⊗ φᵢ` with
`N_k = √(∑_{i<k} cᵢ²)` (meaningful when `truncNormSq k c ≠ 0`). -/
noncomputable def normalizedTrunc {n : ℕ} (k : ℕ) (c : Fin n → ℝ) : CoeffOp n :=
  (Real.sqrt (truncNormSq k c))⁻¹ • truncOp k c

/-- The principal expansion lists orbitals by nonincreasing weight `cᵢ²`. -/
def OrderedWeights {n : ℕ} (c : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i ≤ j → c j ^ 2 ≤ c i ^ 2

/-- An operator has rank at most `k`. -/
def RankLe {n : ℕ} (X : CoeffOp n) (k : ℕ) : Prop :=
  Module.finrank ℝ (LinearMap.range X) ≤ k

/-- Concrete two-orbital test state: `c₀ = 4/5`, `c₁ = 3/5` (unit norm, ordered). -/
noncomputable def witnessC : Fin 2 → ℝ :=
  fun i => if i = 0 then 4 / 5 else 3 / 5

/-- Probability (dimensionless) convention for the squared norm. -/
def probabilityDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.dimensionless

def normConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "‖Ψ‖²"
    unit := "1"
    reference := "normalized two-electron state in the finite model space" }

end NO
