/-
  TH-000005 -- Jahn-Teller Effect (linear E⊗e model)
  Definitions.lean -- Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0

  The Theory Card declares the lower adiabatic surface of the linear E⊗e
  Jahn-Teller model.  We encode it directly over real scalars: Q = (Qθ, Qε)
  is the two-component distortion, ρ = sqrt(Qθ² + Qε²) its radial coordinate,
  and E_-(Q) = (K/2)(Qθ² + Qε²) - |g| sqrt(Qθ² + Qε²).

  The surface formula is the card's declared model input; no electronic
  two-state Hamiltonian is introduced and no unsourced bridge premise is
  added (see report.json.premise_gaps).  Only the minimal Mathlib module
  actually used is imported; no kernel concept covers this theory-specific
  radial surface, so the definitions are local and provisional.
-/
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 0

noncomputable section

namespace JT

/-- Squared norm of the two-component E⊗e distortion Q = (Qθ, Qε). -/
def qsq (Qθ Qε : ℝ) : ℝ := Qθ ^ 2 + Qε ^ 2

/-- Radial distortion coordinate ρ = sqrt(Qθ² + Qε²), the nonnegative
    principal square root used in the card's surface formula. -/
def radius (Qθ Qε : ℝ) : ℝ := Real.sqrt (qsq Qθ Qε)

/-- Lower adiabatic surface of the linear E⊗e Jahn-Teller model:
    E_-(Q) = (K/2)(Qθ² + Qε²) - |g| sqrt(Qθ² + Qε²). -/
def lowerSurface (K g Qθ Qε : ℝ) : ℝ :=
  (K / 2) * qsq Qθ Qε - |g| * radius Qθ Qε

/-- Declared minimum value of the lower surface, -g²/(2K). -/
def minEnergy (K g : ℝ) : ℝ := -(g ^ 2 / (2 * K))

/-- Radius |g|/K of the ring of equivalent minima. -/
def ringRadius (K g : ℝ) : ℝ := |g| / K

/-- Membership in the circle Qθ² + Qε² = (|g|/K)². -/
def OnRing (K g Qθ Qε : ℝ) : Prop :=
  qsq Qθ Qε = (ringRadius K g) ^ 2

end JT
