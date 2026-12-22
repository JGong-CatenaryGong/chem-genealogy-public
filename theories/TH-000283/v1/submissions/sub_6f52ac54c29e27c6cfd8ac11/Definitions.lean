import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Siegert circular-Gaussian field and intensity correlations (TH-000283) — definitions

Model class: a stationary, zero-mean, circular complex Gaussian optical field
`E(t)` (SI: `V·m⁻¹`) observed by ideal homodyne detection, with intensity
`I(t) = |E(t)|²` (SI: `V²·m⁻²`).

The ensemble average `⟨·⟩` is modelled as a total complex-linear, conjugation-compatible,
order-preserving functional on observables; every moment is therefore finite by construction
(the card's "finite fourth moments").

Main definitions exported by this file:

* `Siegert.EnsembleField` — raw ensemble data `(avg, field)`, no hypotheses;
* `Siegert.CircularGaussianField` — the card's model class, with every hypothesis an explicit field;
* `Siegert.EnsembleField.g1` / `Siegert.EnsembleField.g2` — the dimensionless correlations
  `g¹(τ) = ⟨E*(t)E(t+τ)⟩/⟨I⟩` and `g²(τ) = ⟨I(t)I(t+τ)⟩/⟨I⟩²`;
* toy ensembles `Siegert.phaseField` / `Siegert.signField` / `Siegert.driftField` used to show
  that the circular-Gaussian hypothesis cannot be dropped.
-/

namespace Siegert

open ChemLean.Kernel

/-! ### SI dimensions of the field, the intensity and the correlations -/

/-- SI dimension of the electric-field amplitude `E` (`V·m⁻¹`). -/
def fieldDimension : Dimension := Dimension.electricPotential + (-Dimension.length)

/-- SI dimension of the intensity `I = |E|²` (`V²·m⁻²`). -/
def intensityDimension : Dimension := Dimension.pow fieldDimension 2

/-- SI dimension of the two-point field correlation `⟨E*(t) E(t')⟩` (`V²·m⁻²`). -/
def fieldCorrelationDimension : Dimension := Dimension.pow fieldDimension 2

/-- SI dimension of the intensity correlation `⟨I(t) I(t')⟩` (`V⁴·m⁻⁴`). -/
def intensityCorrelationDimension : Dimension := Dimension.pow intensityDimension 2

theorem fieldDimension_eq : fieldDimension = { L := 1, M := 1, T := -3, I := -1 } := by
  ext <;> rfl

theorem intensityDimension_eq : intensityDimension = { L := 2, M := 2, T := -6, I := -2 } := by
  ext <;> rfl

/-- `g¹` is dimensionless: the field correlation and the mean intensity carry the same dimension. -/
theorem g1_dimensionless :
    fieldCorrelationDimension - intensityDimension = Dimension.dimensionless :=
  Dimension.add_neg_cancel _

/-- `g²` is dimensionless: the intensity correlation and the squared mean intensity agree. -/
theorem g2_dimensionless :
    intensityCorrelationDimension - Dimension.pow intensityDimension 2 = Dimension.dimensionless :=
  Dimension.add_neg_cancel _

/-! ### Raw ensemble data (no hypotheses) -/

/-- Instantaneous intensity `I(t, ω) = |E(t, ω)|²`, a real observable in `V²·m⁻²`. -/
def rawIntensity {Ω : Type*} (E : ℝ → Ω → ℂ) (t : ℝ) (ω : Ω) : ℝ := Complex.normSq (E t ω)

/-- Two-point field correlation `⟨E*(t) E(t')⟩` in `V²·m⁻²`. -/
def rawCorrelation {Ω : Type*} (avg : (Ω → ℂ) → ℂ) (E : ℝ → Ω → ℂ) (t t' : ℝ) : ℂ :=
  avg (fun ω => star (E t ω) * E t' ω)

/-- Pseudo-covariance `⟨E(t) E(t')⟩`; it vanishes for a circular field. -/
def rawPseudoCorrelation {Ω : Type*} (avg : (Ω → ℂ) → ℂ) (E : ℝ → Ω → ℂ) (t t' : ℝ) : ℂ :=
  avg (fun ω => E t ω * E t' ω)

/-- Raw data of an optical-field ensemble: the ensemble/time average `avg` of a complex
observable and the field amplitude `field t ω` in `V·m⁻¹`. No hypothesis is attached here. -/
structure EnsembleField (Ω : Type*) where
  avg : (Ω → ℂ) → ℂ
  field : ℝ → Ω → ℂ

namespace EnsembleField

/-- Instantaneous intensity `I(t, ω) = |E(t, ω)|²`. -/
def intensity {Ω : Type*} (F : EnsembleField Ω) (t : ℝ) (ω : Ω) : ℝ :=
  rawIntensity F.field t ω

/-- Two-point field correlation `⟨E*(t) E(t')⟩`. -/
def fieldCorrelation {Ω : Type*} (F : EnsembleField Ω) (t t' : ℝ) : ℂ :=
  rawCorrelation F.avg F.field t t'

/-- Pseudo-covariance `⟨E(t) E(t')⟩`. -/
def pseudoCorrelation {Ω : Type*} (F : EnsembleField Ω) (t t' : ℝ) : ℂ :=
  rawPseudoCorrelation F.avg F.field t t'

/-- Mean intensity `⟨I(t)⟩` at time `t`. -/
def meanIntensityAt {Ω : Type*} (F : EnsembleField Ω) (t : ℝ) : ℝ :=
  (F.avg (fun ω => ((F.intensity t ω : ℝ) : ℂ))).re

/-- Two-time intensity correlation `⟨I(t) I(t')⟩`. -/
def intensityCorrelation {Ω : Type*} (F : EnsembleField Ω) (t t' : ℝ) : ℝ :=
  (F.avg (fun ω => ((F.intensity t ω * F.intensity t' ω : ℝ) : ℂ))).re

/-- Mean intensity `⟨I⟩`, evaluated at the reference time `0`; stationarity makes this the
value at every time. -/
def meanIntensity {Ω : Type*} (F : EnsembleField Ω) : ℝ := F.meanIntensityAt 0

/-- Normalized field correlation `g¹(τ) = ⟨E*(t) E(t+τ)⟩ / ⟨I⟩` (dimensionless). -/
noncomputable def g1 {Ω : Type*} (F : EnsembleField Ω) (τ : ℝ) : ℂ :=
  F.fieldCorrelation 0 τ / (F.meanIntensity : ℂ)

/-- Normalized intensity correlation `g²(τ) = ⟨I(t) I(t+τ)⟩ / ⟨I⟩²` (dimensionless). -/
noncomputable def g2 {Ω : Type*} (F : EnsembleField Ω) (τ : ℝ) : ℝ :=
  F.intensityCorrelation 0 τ / (F.meanIntensity) ^ 2

/-- `g¹` before eliminating the reference time: `⟨E*(t) E(t+τ)⟩ / ⟨I⟩`. -/
noncomputable def g1At {Ω : Type*} (F : EnsembleField Ω) (t τ : ℝ) : ℂ :=
  F.fieldCorrelation t (t + τ) / (F.meanIntensity : ℂ)

/-- `g²` before eliminating the reference time: `⟨I(t) I(t+τ)⟩ / ⟨I⟩²`. -/
noncomputable def g2At {Ω : Type*} (F : EnsembleField Ω) (t τ : ℝ) : ℝ :=
  F.intensityCorrelation t (t + τ) / (F.meanIntensity) ^ 2

theorem intensity_eq {Ω : Type*} (F : EnsembleField Ω) (t : ℝ) (ω : Ω) :
    F.intensity t ω = Complex.normSq (F.field t ω) := rfl

theorem fieldCorrelation_eq {Ω : Type*} (F : EnsembleField Ω) (t t' : ℝ) :
    F.fieldCorrelation t t' = F.avg (fun ω => star (F.field t ω) * F.field t' ω) := rfl

theorem pseudoCorrelation_eq {Ω : Type*} (F : EnsembleField Ω) (t t' : ℝ) :
    F.pseudoCorrelation t t' = F.avg (fun ω => F.field t ω * F.field t' ω) := rfl

theorem meanIntensityAt_eq {Ω : Type*} (F : EnsembleField Ω) (t : ℝ) :
    F.meanIntensityAt t = (F.avg (fun ω => ((Complex.normSq (F.field t ω) : ℝ) : ℂ))).re := rfl

theorem intensityCorrelation_eq_def {Ω : Type*} (F : EnsembleField Ω) (t t' : ℝ) :
    F.intensityCorrelation t t'
      = (F.avg (fun ω => ((Complex.normSq (F.field t ω) * Complex.normSq (F.field t' ω) : ℝ)
          : ℂ))).re := rfl

theorem meanIntensity_eq {Ω : Type*} (F : EnsembleField Ω) :
    F.meanIntensity = F.meanIntensityAt 0 := rfl

theorem g1_eq {Ω : Type*} (F : EnsembleField Ω) (τ : ℝ) :
    F.g1 τ = F.fieldCorrelation 0 τ / (F.meanIntensity : ℂ) := rfl

theorem g2_eq {Ω : Type*} (F : EnsembleField Ω) (τ : ℝ) :
    F.g2 τ = F.intensityCorrelation 0 τ / (F.meanIntensity) ^ 2 := rfl

theorem g1At_eq {Ω : Type*} (F : EnsembleField Ω) (t τ : ℝ) :
    F.g1At t τ = F.fieldCorrelation t (t + τ) / (F.meanIntensity : ℂ) := rfl

theorem g2At_eq {Ω : Type*} (F : EnsembleField Ω) (t τ : ℝ) :
    F.g2At t τ = F.intensityCorrelation t (t + τ) / (F.meanIntensity) ^ 2 := rfl

end EnsembleField

/-! ### The card's model class -/

/-- A stationary, zero-mean, circular complex Gaussian optical field, in abstract moment form.

Every hypothesis is an explicit structure field:

* `avg_add`, `avg_smul` — `⟨·⟩` is complex-linear on observables;
* `avg_conj` — `⟨X*⟩ = ⟨X⟩*` (the average of a conjugated observable is the conjugate average);
* `avg_nonneg` — `⟨X⟩ ≥ 0` for a nonnegative real observable `X`;
* `mean_zero` — zero-mean field, `⟨E(t)⟩ = 0`;
* `circular` — circular symmetry at second order, `⟨E(t) E(t')⟩ = 0`;
* `stationary` — the two-point field correlation is invariant under time translation;
* `wick` — the circular-Gaussian fourth-moment (Isserlis/Wick) factorization;
* `meanIntensity_pos` — `0 < ⟨I⟩`.

Finiteness of the fourth moments is built into the model: `avg` is a total functional, so every
moment displayed here is a finite complex number. -/
structure CircularGaussianField (Ω : Type*) extends EnsembleField Ω where
  avg_add : ∀ X Y : Ω → ℂ, avg (fun ω => X ω + Y ω) = avg X + avg Y
  avg_smul : ∀ (c : ℂ) (X : Ω → ℂ), avg (fun ω => c * X ω) = c * avg X
  avg_conj : ∀ X : Ω → ℂ, avg (fun ω => star (X ω)) = star (avg X)
  avg_nonneg : ∀ X : Ω → ℝ, (∀ ω, 0 ≤ X ω) → 0 ≤ (avg (fun ω => ((X ω : ℝ) : ℂ))).re
  mean_zero : ∀ t : ℝ, avg (field t) = 0
  circular : ∀ t t' : ℝ, rawPseudoCorrelation avg field t t' = 0
  stationary : ∀ s t t' : ℝ,
    rawCorrelation avg field (t + s) (t' + s) = rawCorrelation avg field t t'
  wick : ∀ t₁ t₂ t₃ t₄ : ℝ,
    avg (fun ω => star (field t₁ ω) * field t₂ ω * (star (field t₃ ω) * field t₄ ω))
      = rawCorrelation avg field t₁ t₂ * rawCorrelation avg field t₃ t₄
        + rawCorrelation avg field t₁ t₄ * rawCorrelation avg field t₃ t₂
  meanIntensity_pos : 0 < (avg (fun ω => ((rawIntensity field 0 ω : ℝ) : ℂ))).re

namespace CircularGaussianField

/-- `⟨·⟩` annihilates the zero observable (derived from `avg_smul`, not an extra hypothesis). -/
theorem avg_zero {Ω : Type*} (F : CircularGaussianField Ω) : F.avg (fun _ => 0) = 0 := by
  have h := F.avg_smul 0 (fun _ : Ω => (0 : ℂ))
  simpa using h

/-- Unpacking: zero mean, `⟨E(t)⟩ = 0`. -/
theorem field_mean_zero {Ω : Type*} (F : CircularGaussianField Ω) (t : ℝ) :
    F.avg (F.field t) = 0 := F.mean_zero t

/-- Unpacking: circularity, `⟨E(t) E(t')⟩ = 0`. -/
theorem pseudoCorrelation_eq_zero {Ω : Type*} (F : CircularGaussianField Ω) (t t' : ℝ) :
    F.pseudoCorrelation t t' = 0 := F.circular t t'

/-- Unpacking: stationarity of the two-point field correlation. -/
theorem fieldCorrelation_stationary {Ω : Type*} (F : CircularGaussianField Ω) (s t t' : ℝ) :
    F.fieldCorrelation (t + s) (t' + s) = F.fieldCorrelation t t' := F.stationary s t t'

/-- Unpacking: the circular-Gaussian fourth-moment factorization, stated with the exported
two-point correlation `Siegert.EnsembleField.fieldCorrelation`. -/
theorem fourth_moment_factorization {Ω : Type*} (F : CircularGaussianField Ω)
    (t₁ t₂ t₃ t₄ : ℝ) :
    F.avg (fun ω => star (F.field t₁ ω) * F.field t₂ ω * (star (F.field t₃ ω) * F.field t₄ ω))
      = F.fieldCorrelation t₁ t₂ * F.fieldCorrelation t₃ t₄
        + F.fieldCorrelation t₁ t₄ * F.fieldCorrelation t₃ t₂ := F.wick t₁ t₂ t₃ t₄

/-- Unpacking: `0 < ⟨I⟩`. -/
theorem meanIntensityAt_zero_pos {Ω : Type*} (F : CircularGaussianField Ω) :
    0 < F.meanIntensityAt 0 := F.meanIntensity_pos

end CircularGaussianField

/-! ### Toy ensembles (outside the model class) -/

/-- A four-phase field `E(t, ω) ∈ {1, i, -1, -i}` with uniform ensemble average.
It is stationary, zero-mean, circular (`⟨E²⟩ = 0`) and has `⟨I⟩ = 1`, but it is not Gaussian. -/
noncomputable def phaseField : EnsembleField (Bool × Bool) where
  avg X := (X (false, false) + X (false, true) + X (true, false) + X (true, true)) / 4
  field _ ω := (if ω.1 then (1 : ℂ) else -1) * (if ω.2 then Complex.I else 1)

/-- A real two-phase field `E(t, ω) ∈ {1, -1}` with uniform ensemble average.
It is stationary and zero-mean with `⟨I⟩ = 1`, but it is not circular (`⟨E²⟩ = 1`). -/
noncomputable def signField : EnsembleField Bool where
  avg X := (X true + X false) / 2
  field _ ω := if ω then (1 : ℂ) else -1

/-- A slowly drifting two-phase field `E(t, ω) = (1 + t)·(±1)`; it is zero-mean but not
stationary. -/
noncomputable def driftField : EnsembleField Bool where
  avg X := (X true + X false) / 2
  field t ω := if ω then ((1 + t : ℝ) : ℂ) else ((-(1 + t) : ℝ) : ℂ)

end Siegert
