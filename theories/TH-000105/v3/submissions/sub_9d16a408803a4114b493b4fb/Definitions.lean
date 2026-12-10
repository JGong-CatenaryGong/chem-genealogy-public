/-
Fano discrete–continuum interference lineshape (TH-000105).

Definitions of the standard single-resonance Fano model: the
continuum-normalized profile `F_q(ε) = D^2 (q + ε)^2 / (1 + ε^2)`, the reduced
energy `ε = 2 (E - E_r) / Γ`, the energy-axis lineshape, and the convention
record used for the kernel `QuantityConvention` interface.

Analytic content lives in `Statements.lean`; the bundled form of the theory
card statement is proved in `Proofs.lean` and re-exported by `Theory.lean`.
-/
import ChemLean.Kernel.Units
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace FANO

open ChemLean.Kernel

/-- Convention attached to the continuum-normalized Fano profile:
symbol `F_q(ε)`, dimensionless (continuum-normalized) unit, reference value
`D^2` approached as `|ε| → ∞`. -/
def fanoConvention : QuantityConvention :=
  { symbol := "F_q(ε)"
    unit := "1 (continuum-normalized)"
    reference := "continuum intensity D^2 at |ε| → ∞" }

noncomputable section

/-- The continuum-normalized single-resonance Fano profile
`F_q(ε) = D^2 (q + ε)^2 / (1 + ε^2)`.

`D` is the pathway-dependent scale, `q` the real asymmetry parameter and `ε`
the reduced energy. -/
def profile (D q ε : ℝ) : ℝ := D ^ 2 * (q + ε) ^ 2 / (1 + ε ^ 2)

/-- Reduced energy `ε = 2 (E - E_r) / Γ` of the standard Fano model.
`E_r` is the discrete resonance energy and `Γ > 0` the resonance width. -/
def reducedEnergy (Γ E_r E : ℝ) : ℝ := 2 * (E - E_r) / Γ

/-- The Fano profile as a function of the physical energy `E`,
i.e. `F_q(ε(E))` with `ε(E) = 2 (E - E_r) / Γ`. -/
def lineShape (D q Γ E_r : ℝ) (E : ℝ) : ℝ := profile D q (reducedEnergy Γ E_r E)

end

/-- The denominator `1 + ε^2` of the profile is strictly positive. -/
theorem one_add_sq_pos (ε : ℝ) : 0 < 1 + ε ^ 2 := by
  positivity

/-- The profile is nonnegative for every real scale, asymmetry and reduced energy. -/
theorem profile_nonneg (D q ε : ℝ) : 0 ≤ profile D q ε := by
  unfold profile
  positivity

/-- For a nonzero scale the profile vanishes exactly at the destructive-interference
point `ε = -q`. -/
theorem profile_eq_zero_iff (D q ε : ℝ) (hD : D ≠ 0) :
    profile D q ε = 0 ↔ ε = -q := by
  unfold profile
  have hden : (1 + ε ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos ε)
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hden0)
    · have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
      have hsum : q + ε = 0 := by
        have hsq : (q + ε) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hnum with h | h
          · exact absurd h hD2
          · exact h
        exact sq_eq_zero_iff.mp hsq
      linarith
    · exact absurd hden0 hden
  · intro h
    subst h
    simp

end FANO
