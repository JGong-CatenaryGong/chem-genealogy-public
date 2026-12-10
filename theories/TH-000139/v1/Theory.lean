/-
# Memorylessness and uniqueness of exponential decay (card `TH-000139`)

Entry point of the formalization.  A continuous survival function `S` on `[0, ∞)` with full
support (`S t > 0`), values in the probability range (`S t ≤ 1`) and the memoryless equation
`S (s + t) = S s * S t` is necessarily exponential, `S t = e^{-λ t}`, with a **unique** rate
`λ ≥ 0`; consequently the hazard rate `f / S = -S' / S` is the constant `λ`, the conditional
survival `Pr (T > s + t | T > s)` does not depend on the age `s`, and a *proper* lifetime law
(`S t₀ < 1` for some `t₀ > 0`) has `λ > 0`, the degenerate case `λ = 0` being exactly the
improper law `S ≡ 1`.

The chemistry-facing corollaries `MemFree.firstOrder_fraction_age_independent` and
`MemFree.firstOrder_halfLife` transport the statement to first-order decay of a concentration
trajectory, reusing the kernel's `ChemLean.Kernel.ConcentrationTrajectory` and
`ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife`.
-/
import Proofs

namespace MemFree

open Set

/-- Card `TH-000139`, main clause: a continuous, full-support, probability-valued survival
function satisfying the memoryless equation is exponential, and the rate is unique. -/
theorem memoryless_theorem (L : SurvivalLaw) : UniquenessStatement L :=
  unique_exponential L

/-- Card `TH-000139`, assembled form: uniqueness of the exponential form together with the
conditional-survival reading of memorylessness, the constant hazard rate, and the
proper/degenerate dichotomy (`λ > 0` unless `S ≡ 1`). -/
theorem memoryless_theorem_assembled (L : SurvivalLaw) :
    UniquenessStatement L ∧ ResidualRatioStatement L ∧
      (∀ lam : ℝ, 0 ≤ lam → ConstantHazardStatement lam) ∧
        (ProperLifetimeStatement L →
          ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, 0 ≤ t → L.S t = expSurvival lam t) :=
  ⟨unique_exponential L, residualRatio_eq_survival L, fun lam _ => hazard_constant lam,
    lambda_pos_of_proper L⟩

end MemFree
