/-
Statement wrappers for the Born statistical interpretation (`TH-000154`).

Each wrapper collects one clause of the theory card as a single `Prop`, so that the
proofs in `Proofs.lean` can be stated as a conjunction of independently checkable
components.
-/
import Definitions

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal ComplexInnerProductSpace

namespace Born

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Card clause: a normalized wavefunction has total Born probability one, the Born
density is a real nonnegative normalized density, and every region probability lies
in the unit interval. -/
def NormalizationStatement (Ψ : Wavefunction X μ) : Prop :=
  probability Ψ Set.univ = 1 ∧
  (∫⁻ x, densityENN Ψ x ∂μ = 1) ∧
  (∫ x, ((density Ψ x : ℝ≥0) : ℝ) ∂μ = 1) ∧
  (∀ s : Set X, 0 ≤ probability Ψ s) ∧
  (∀ s : Set X, probability Ψ s ≤ 1)

/-- Card clause: Born probabilities are finitely additive on disjoint regions, sum to
one on complementary regions, and are monotone under inclusion. -/
def AdditivityStatement (Ψ : Wavefunction X μ) : Prop :=
  (∀ s : Set X, MeasurableSet s → probability Ψ s + probability Ψ sᶜ = 1) ∧
  (∀ s t : Set X, Disjoint s t → MeasurableSet t →
    probability Ψ (s ∪ t) = probability Ψ s + probability Ψ t) ∧
  (∀ s t : Set X, s ⊆ t → probability Ψ s ≤ probability Ψ t)

/-- Card clause: the Born density induces an honest probability measure on
configuration space, whose value on a region is the Born probability of that region. -/
def DensityMeasureStatement (Ψ : Wavefunction X μ) : Prop :=
  IsProbabilityMeasure (μ.withDensity (densityENN Ψ)) ∧
  (∀ s : Set X, MeasurableSet s →
    μ.withDensity (densityENN Ψ) s = ENNReal.ofReal (probability Ψ s))

/-- The bundled probabilistic content of the Born interpretation for one state. -/
def MainStatement (Ψ : Wavefunction X μ) : Prop :=
  NormalizationStatement Ψ ∧ AdditivityStatement Ψ ∧ DensityMeasureStatement Ψ

/-- Card clause: the expectation value of a Hermitian observable is real, and equals
its own real part. -/
def ExpectationStatement : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : HermitianOperator E) (ψ : E),
    (expectation A ψ).im = 0 ∧ expectation A ψ = ((expectation A ψ).re : ℂ)

/-- Card clause: expanding a normalized state in an orthonormal basis gives
coefficients whose squared moduli sum to one. -/
def ExpansionStatement : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι : Type*) (b : HilbertBasis ι ℂ E) (Ψ : E),
    ‖Ψ‖ = 1 → ∑' i, ‖coefficient b Ψ i‖ ^ 2 = 1

/-- Card clause: an unnormalized trial function does not carry a normalized
probability density; rescaling by `c` rescales the total mass by `‖c‖²`. -/
def UnnormalizedStatement : Prop :=
  ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (Ψ : Wavefunction X μ) (c : ℂ),
    mass (fun x => c • Ψ x) μ = ‖c‖ ^ 2 * mass (fun x => Ψ x) μ

end Born
