/-
Born statistical interpretation and normalization.

This file fixes the vocabulary of the theory card `TH-000154`: normalized
wavefunctions on a configuration space, the Born probability density, the
probability of a configuration region, Hermitian observables together with their
expectation values, and expansion coefficients in an orthonormal (Hilbert) basis.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal ComplexInnerProductSpace

namespace Born

/-! ### Configuration space, square integrability and normalized states -/

variable {X : Type*} [MeasurableSpace X]

/-- A complex-valued function is *square integrable* with respect to `μ` when the
squared modulus `x ↦ ‖f x‖ ^ 2` is integrable. This is the concrete form of
`Memℒp f 2 μ` used throughout the artifact. -/
def SquareIntegrable (f : X → ℂ) (μ : Measure X) : Prop :=
  Integrable (fun x => ‖f x‖ ^ 2) μ

/-- A normalized wavefunction on the configuration space `X` equipped with the
volume element `μ` (`dτ` in the card's notation). The field `normalized` is the
Born normalization condition `∫ ‖Ψ‖² dτ = 1`. -/
structure Wavefunction (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The wavefunction as a complex-valued function on configuration space. -/
  toFun : X → ℂ
  /-- The wavefunction is measurable. -/
  measurable_toFun : Measurable toFun
  /-- The wavefunction is square integrable. -/
  squareIntegrable_toFun : SquareIntegrable toFun μ
  /-- The Born normalization condition `∫ ‖Ψ‖² dτ = 1`. -/
  normalized : ∫ x, ‖toFun x‖ ^ 2 ∂μ = 1

namespace Wavefunction

variable {μ : Measure X}

instance : CoeFun (Wavefunction X μ) (fun _ => X → ℂ) := ⟨toFun⟩

@[simp]
theorem coe_toFun (Ψ : Wavefunction X μ) : ⇑Ψ = Ψ.toFun := rfl

/-- Square integrability, restated for the coerced function. -/
theorem squareIntegrable (Ψ : Wavefunction X μ) : SquareIntegrable Ψ μ :=
  Ψ.squareIntegrable_toFun

/-- Integrability of the squared modulus, in the form used by the integral API. -/
theorem integrable_normSq (Ψ : Wavefunction X μ) : Integrable (fun x => ‖Ψ x‖ ^ 2) μ :=
  Ψ.squareIntegrable_toFun

end Wavefunction

/-! ### Born probability density and the probability of a region -/

/-- The Born probability density `|Ψ|²`, packaged as a nonnegative real number. -/
def density {μ : Measure X} (Ψ : Wavefunction X μ) : X → ℝ≥0 :=
  fun x => ⟨‖Ψ x‖ ^ 2, sq_nonneg _⟩

@[simp]
theorem density_coe {μ : Measure X} (Ψ : Wavefunction X μ) (x : X) :
    ((density Ψ x : ℝ≥0) : ℝ) = ‖Ψ x‖ ^ 2 := rfl

theorem density_nonneg {μ : Measure X} (Ψ : Wavefunction X μ) (x : X) : 0 ≤ density Ψ x :=
  (density Ψ x).coe_nonneg

/-- The same density as an `ℝ≥0∞`-valued function, suitable for `Measure.withDensity`. -/
def densityENN {μ : Measure X} (Ψ : Wavefunction X μ) : X → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (‖Ψ x‖ ^ 2)

theorem measurable_densityENN {μ : Measure X} (Ψ : Wavefunction X μ) :
    Measurable (densityENN Ψ) :=
  ENNReal.measurable_ofReal.comp (Ψ.measurable_toFun.norm.pow_const 2)

/-- The Born rule: the probability of finding the particle in the region `s` is
`∫_s ‖Ψ‖² dτ`. -/
def probability {μ : Measure X} (Ψ : Wavefunction X μ) (s : Set X) : ℝ :=
  ∫ x in s, ‖Ψ x‖ ^ 2 ∂μ

/-- Total mass of an arbitrary (not necessarily normalized) trial function. -/
def mass (f : X → ℂ) (μ : Measure X) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂μ

/-! ### Admissible state functions -/

/-- A function is single-valued when equal arguments have equal values. For Lean
functions this holds definitionally; the predicate records the card's requirement
explicitly so that it can be projected. -/
def SingleValued (f : X → ℂ) : Prop := ∀ ⦃x y : X⦄, x = y → f x = f y

omit [MeasurableSpace X] in
theorem singleValued_of_function (f : X → ℂ) : SingleValued f := by
  intro x y hxy
  rw [hxy]

section Admissible

variable [TopologicalSpace X]

/-- The card's admissibility requirements on state functions: single-valued,
continuous, and square integrable. -/
def AdmissibleState (f : X → ℂ) (μ : Measure X) : Prop :=
  SingleValued f ∧ Continuous f ∧ SquareIntegrable f μ

theorem admissible_singleValued {f : X → ℂ} {μ : Measure X} (hf : AdmissibleState f μ) :
    SingleValued f := hf.1

theorem admissible_continuous {f : X → ℂ} {μ : Measure X} (hf : AdmissibleState f μ) :
    Continuous f := hf.2.1

theorem admissible_squareIntegrable {f : X → ℂ} {μ : Measure X} (hf : AdmissibleState f μ) :
    SquareIntegrable f μ := hf.2.2

/-- An admissible state function together with the Born normalization condition
is a normalized wavefunction. -/
def AdmissibleState.toWavefunction {f : X → ℂ} {μ : Measure X} (hf : AdmissibleState f μ)
    (hmeas : Measurable f) (hnorm : ∫ x, ‖f x‖ ^ 2 ∂μ = 1) : Wavefunction X μ where
  toFun := f
  measurable_toFun := hmeas
  squareIntegrable_toFun := hf.2.2
  normalized := hnorm

end Admissible

/-! ### Hermitian observables and expectation values -/

section Observable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A Hermitian (self-adjoint) observable on a complex inner product space,
encoded by linearity together with symmetry of its inner-product form. -/
structure HermitianOperator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The underlying action on state vectors. -/
  toFun : E → E
  /-- Additivity. -/
  map_add : ∀ x y : E, toFun (x + y) = toFun x + toFun y
  /-- Complex homogeneity. -/
  map_smul : ∀ (c : ℂ) (x : E), toFun (c • x) = c • toFun x
  /-- Hermiticity: `⟨Âφ, ψ⟩ = ⟨φ, Âψ⟩` for all states. -/
  isHermitian : ∀ x y : E, ⟪toFun x, y⟫ = ⟪x, toFun y⟫

namespace HermitianOperator

instance : CoeFun (HermitianOperator E) (fun _ => E → E) := ⟨toFun⟩

@[simp]
theorem coe_toFun (A : HermitianOperator E) : ⇑A = A.toFun := rfl

end HermitianOperator

/-- The expectation value `⟨A⟩ = ∫ Ψ* Â Ψ dτ`, written as the inner product
`⟪Ψ, Â Ψ⟫`. Mathlib's inner product is conjugate-linear in its first argument,
so this is exactly the card's `∫ Ψ* Â Ψ dτ`. -/
def expectation (A : HermitianOperator E) (ψ : E) : ℂ :=
  ⟪ψ, A ψ⟫

/-- The coefficient of the state `Ψ` along the `i`-th basis vector, i.e.
`c_i = ⟪ψ_i, Ψ⟫`. -/
def coefficient {ι : Type*} (b : HilbertBasis ι ℂ E) (Ψ : E) (i : ι) : ℂ :=
  ⟪b i, Ψ⟫

end Observable

end Born
