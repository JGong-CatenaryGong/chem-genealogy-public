/-
  Patterson autocorrelation and phase-information loss.
  Statements file: the card statements as `Prop`-valued specifications.
-/
import Definitions

namespace Patterson

open MeasureTheory Complex

/-- Statement (continuous). The Patterson function is inversion symmetric:
`P(-u) = P(u)` for every real density and every translation-invariant measure. -/
abbrev patterson_neg_statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddRightInvariant] (ρ : E → ℝ) (u : E),
    patterson μ ρ (-u) = patterson μ ρ u

/-- Statement (continuous). Translating the density does not change its Patterson
function: `P_{τ_t ρ} = P_ρ`. -/
abbrev patterson_translate_statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddRightInvariant] (ρ : E → ℝ) (t u : E),
    patterson μ (translateDensity ρ t) u = patterson μ ρ u

/-- Statement (discrete). The Patterson map of a point-atom model is inversion
symmetric. -/
abbrev pattersonMap_neg_statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : Type) [Fintype ι]
    (M : AtomicModel ι E) (u : E), M.pattersonMap (-u) = M.pattersonMap u

/-- Statement (discrete). The Fourier coefficients of the Patterson map are the
squared structure-factor amplitudes `|F(G)|² = F(G) · conj F(G)`. -/
abbrev pattersonFourier_absSq_statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : Type) [Fintype ι]
    (M : AtomicModel ι E) (G : E),
    M.pattersonFourier G = M.structureFactor G * (starRingEnd ℂ) (M.structureFactor G)

/-- Statement (discrete). Distinct point-atom models can share the same Patterson
map: the Patterson map does not determine the crystal structure. -/
abbrev patterson_noninjective_statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : E), t ≠ 0 →
    ∃ M₁ M₂ : AtomicModel Unit E, M₁ ≠ M₂ ∧ ∀ u, M₁.pattersonMap u = M₂.pattersonMap u

/-- Statement (discrete). Rigid translation of a point-atom model leaves its
Patterson map unchanged while multiplying the structure factor by a unit-modulus
phase; hence the measurable intensity `|F|²` carries no phase information. -/
abbrev phase_loss_statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : Type) [Fintype ι]
    (M : AtomicModel ι E) (t G : E),
    (∀ u, (M.shift t).pattersonMap u = M.pattersonMap u) ∧
      (M.shift t).structureFactor G = cexp (I * (inner ℝ G t : ℂ)) * M.structureFactor G ∧
      ‖(M.shift t).structureFactor G‖ = ‖M.structureFactor G‖

end Patterson
