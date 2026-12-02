/-
  TH-000103 -- Phase-Matched Second-Harmonic Generation (SHG)
  Definitions.lean -- Lean 4.36.0 / mathlib v4.36.0

  The Theory Card states the undepleted-pump scalar coupled-wave intensity law
  as a given relation.  We encode that law as a definition over real scalars
  and prove its stated consequences in Proofs.lean.  `Real.sinc` from mathlib
  has exactly the card's convention (sin x / x off zero, 1 at zero), so no
  local re-definition of sinc is introduced.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 0

noncomputable section

namespace SHG

/-- Wave-vector mismatch: Δk = k₂ - 2 k₁. -/
def deltaK (k1 k2 : ℝ) : ℝ := k2 - 2 * k1

/-- Undepleted-pump second-harmonic intensity
    I₂(L) = η I₁² L² sinc²(Δk L / 2).
    η, I₁, Δk and L are real scalars; η is independent of L in this model. -/
def shgIntensity (eta I1 L dk : ℝ) : ℝ :=
  eta * I1 ^ 2 * L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2

/-- Zero-conversion locus for fixed nonzero mismatch:
    Δk L / 2 = m π for a nonzero integer m. -/
def PhaseMismatchZero (dk L : ℝ) : Prop :=
  ∃ m : ℤ, m ≠ 0 ∧ dk * L / 2 = (m : ℝ) * Real.pi

end SHG
