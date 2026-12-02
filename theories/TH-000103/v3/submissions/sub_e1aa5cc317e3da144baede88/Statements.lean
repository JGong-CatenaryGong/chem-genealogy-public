/-
  Statements.lean -- exact claims of the SHG Theory Card, encoded as Props.
  No proof terms live in this module.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section

namespace SHG

/-- Phase matching Δk = 0 gives I₂ = η I₁² L². -/
def PhaseMatchingStatement : Prop :=
  ∀ eta I1 L : ℝ, shgIntensity eta I1 L 0 = eta * I1 ^ 2 * L ^ 2

/-- For fixed nonzero Δk, conversion vanishes at Δk L / 2 = m π, m ∈ ℤ \ {0}. -/
def ZeroLocusStatement : Prop :=
  ∀ eta I1 dk L : ℝ, dk ≠ 0 → PhaseMismatchZero dk L →
    shgIntensity eta I1 L dk = 0

/-- For fixed nonzero Δk the conversion is bounded in L:
    |I₂(L)| ≤ |η| I₁² · 4 / Δk², with no dependence on L in the bound. -/
def MismatchBoundStatement : Prop :=
  ∀ eta I1 dk : ℝ, dk ≠ 0 → ∀ L : ℝ,
    |shgIntensity eta I1 L dk| ≤ |eta| * I1 ^ 2 * 4 / dk ^ 2

/-- Δk is k₂ - 2 k₁. -/
def DeltaKStatement : Prop :=
  ∀ k1 k2 : ℝ, deltaK k1 k2 = k2 - 2 * k1

/-- Coherent quadratic growth at phase matching is strictly increasing in L≥0. -/
def QuadraticGrowthStatement : Prop :=
  ∀ L1 L2 : ℝ, 0 ≤ L1 → L1 < L2 →
    shgIntensity 1 1 L1 0 < shgIntensity 1 1 L2 0

/-- Non-vacuity witnesses: I₂(3) = 36 at Δk = 0 with η = 1, I₁ = 2, and
    I₂(π) = 0 at Δk = 2 (the m = 1 zero of the sinc factor). -/
def NontrivialityStatement : Prop :=
  shgIntensity 1 2 3 0 = 36 ∧
    ∃ L : ℝ, L ≠ 0 ∧ shgIntensity 1 2 L 2 = 0

end SHG
