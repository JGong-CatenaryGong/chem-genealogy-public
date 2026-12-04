/-
  TH-000005 -- Jahn-Teller Effect (linear E⊗e model)
  Statements.lean -- the Theory Card's claims encoded as Props.
  No proof terms live in this module.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section

namespace JT

/-- Card claim: -g²/(2K) is a global lower bound of the lower adiabatic
    surface and is attained by some distortion. -/
def MinimumValueStatement : Prop :=
  ∀ K g : ℝ, 0 < K →
    (∀ Qθ Qε : ℝ, minEnergy K g ≤ lowerSurface K g Qθ Qε) ∧
    (∃ Qθ Qε : ℝ, lowerSurface K g Qθ Qε = minEnergy K g)

/-- Card claim: the minimum is attained exactly on the circle
    Qθ² + Qε² = (|g|/K)². -/
def MinimizerLocusStatement : Prop :=
  ∀ K g Qθ Qε : ℝ, 0 < K →
    (lowerSurface K g Qθ Qε = minEnergy K g ↔
      Qθ ^ 2 + Qε ^ 2 = (|g| / K) ^ 2)

/-- Card description: the lower surface has a continuous ring of equivalent
    minima, not a single distorted geometry.  For K > 0 and g ≠ 0, every
    admissible first component x with |x| ≤ |g|/K extends to a minimizer. -/
def RingContinuumStatement : Prop :=
  ∀ K g : ℝ, 0 < K → g ≠ 0 →
    ∀ x : ℝ, |x| ≤ |g| / K →
      ∃ y : ℝ, lowerSurface K g x y = minEnergy K g ∧
        x ^ 2 + y ^ 2 = (|g| / K) ^ 2

/-- Non-vacuity check (not a definition expansion): two distinct explicit
    minimizers at K = g = 1, a strictly larger off-ring value, and two
    provably distinct minimizer points for the same parameters. -/
def NontrivialityStatement : Prop :=
  (lowerSurface 1 1 1 0 = minEnergy 1 1) ∧
  (lowerSurface 1 1 0 1 = minEnergy 1 1) ∧
  (minEnergy 1 1 < lowerSurface 1 1 0 0) ∧
  (∃ Q1 Q2 : ℝ × ℝ, Q1 ≠ Q2 ∧
     lowerSurface 1 1 Q1.1 Q1.2 = minEnergy 1 1 ∧
     lowerSurface 1 1 Q2.1 Q2.2 = minEnergy 1 1)

end JT
