import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Rabi oscillations (TH-000091) vs Manley–Rowe photon-flux relations (TH-000102)

Both endpoints describe a **balanced exchange along a one-dimensional evolution
parameter** (time `t` for the driven two-level Rabi model, propagation coordinate
`z` for the lossless three-wave Manley–Rowe model) admitting a linear invariant:

* left: `P_e(t) + P_g(t) = 1`, with `P_g = 1 − P_e` and opposite derivatives
  `P_e' = −P_g'`;
* right: `dΦ₁/dz = dΦ₂/dz = −dΦ₃/dz`, giving the invariants
  `Φ₁+Φ₃`, `Φ₂+Φ₃`, `Φ₁−Φ₂` and (with `ω₃ = ω₁ + ω₂`) total intensity conservation.

This file introduces the Rabi ground-state probability `groundProbability`, the
population exchange rate `rabiExchangeRate`, and the abstract two-channel balance
predicate `twoChannelBalance`.
-/

namespace ChemRelation

/-- Ground-state probability of the driven two-level system: `P_g = 1 − P_e`. -/
noncomputable def groundProbability (Delta Omega t : ℝ) : ℝ :=
  1 - RABI.excitedProbability Delta Omega t

/-- Exchange rate of the Rabi population balance: the derivative of `P_e(t)` from
`P_e(t) = (Ω²/Ω_R²) sin²(Ω_R t/2)`, i.e. `(Ω²/Ω_R²)(Ω_R/2) sin(Ω_R t)` even without
dividing by `Ω_R`. -/
noncomputable def rabiExchangeRate (Delta Omega t : ℝ) : ℝ :=
  RABI.transferAmplitude Delta Omega * (RABI.generalizedRabiFrequency Delta Omega / 2) *
    Real.sin (RABI.generalizedRabiFrequency Delta Omega * t)

/-- Abstract two-channel balance along a one-dimensional parameter: the first profile
has derivative `R` and the second `−R` at every point. -/
def twoChannelBalance (P1 P2 : MANLEY.Profile) (R : MANLEY.Profile) : Prop :=
  ∀ z : ℝ, HasDerivAt P1 (R z) z ∧ HasDerivAt P2 (-(R z)) z

end ChemRelation
