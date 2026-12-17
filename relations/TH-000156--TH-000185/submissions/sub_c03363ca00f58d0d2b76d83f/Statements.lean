import Definitions

/-!
# ChemRelation — statements

The relation is a conditional composition at the harmonic limit of the Morse
spacing: the left CCR theorem supplies `ħ/2 ≤ σ_A σ_B`, the right anharmonic
spacing converges to `ħ ω` as `D_e → ∞`, and therefore the limiting gap is at
most `2 ω σ_A σ_B`, with equality precisely at Heisenberg saturation.
-/

noncomputable section

namespace ChemRelation

open scoped ComplexInnerProductSpace ComplexConjugate

open CCR MORSE
open Filter Topology

/-- The `D_e → ∞` limit of the Morse adjacent spacing is `ħ ω`. -/
def spacingTendstoStatement : Prop :=
  ∀ (hbar omega : ℝ) (v : ℕ),
    Tendsto (fun De : ℝ => MORSE.spacing hbar omega De v) atTop (𝓝 (hbar * omega))

/-- Dimension compatibility: `[ħ] · [ω] = [energy]`, using the left action
dimension and the right Morse angular-frequency and energy dimensions. -/
def dimensionCompatibilityStatement : Prop :=
  ChemLean.Kernel.Dimension.action + MORSE.angularFrequencyDimension =
    MORSE.energyDimension

/-- Harmonic-limit gap versus the Heisenberg uncertainty product: for any
self-adjoint bounded operator pair satisfying the state-level CCR, the limiting
Morse gap `ħ ω` is bounded by `2 ω σ_A σ_B`; equality holds exactly when the
Heisenberg bound is saturated. -/
def harmonicGapBoundStatement : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →L[ℂ] H},
    IsSelfAdjoint A → IsSelfAdjoint B → ∀ {ψ : H}, ‖ψ‖ = 1 →
    ∀ {hbar omega : ℝ}, 0 < hbar → 0 < omega →
      ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I →
      harmonicSpacing hbar omega ≤ 2 * omega * (stdDev A ψ * stdDev B ψ) ∧
        (harmonicSpacing hbar omega = 2 * omega * (stdDev A ψ * stdDev B ψ) ↔
          stdDev A ψ * stdDev B ψ = hbar / 2)

/-- For finite positive `D_e`, the anharmonic Morse spacing is strictly below
the harmonic limit `ħ ω` whenever `ħ ω > 0`. -/
def spacingStrictBelowStatement : Prop :=
  ∀ (hbar omega De : ℝ) (v : ℕ), 0 < De → 0 < hbar * omega →
    MORSE.spacing hbar omega De v < harmonicSpacing hbar omega

/-- Composite relation result. -/
def ResultStatement : Prop :=
  spacingTendstoStatement ∧ dimensionCompatibilityStatement ∧
    harmonicGapBoundStatement ∧ spacingStrictBelowStatement

/-- Concrete two-level witness at `ħ=2, ω=1`: the left sharp pair
(`σ_z`, `σ_y`, `ψ`) saturates the bound with product `1`, the harmonic scale is
`2`, and the finite Morse spacing at `D_e=1, v=0` is `0 < 2`. -/
def witnessStatement : Prop :=
  CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi = 1 ∧
  harmonicSpacing 2 1 = 2 ∧
  2 * 1 * (CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi) =
    harmonicSpacing 2 1 ∧
  MORSE.spacing 2 1 1 0 = 0 ∧
  MORSE.spacing 2 1 1 0 < harmonicSpacing 2 1

end ChemRelation
