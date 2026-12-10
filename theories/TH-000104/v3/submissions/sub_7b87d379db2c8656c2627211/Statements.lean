import Proofs

/-!
# PURCELL — card-facing statements (TH-000104)

Statements as they appear on the Theory Card, in the namespace
`PURCELL.Card`, delegating to the proofs.
-/

namespace PURCELL.Card

/-- **Card statement.** For an emitter at the electric-field maximum of a single
resonant cavity mode with aligned dipole, narrow linewidth and weak coupling,
the ideal Purcell factor `F_P = (3/(4π²))(λ/n)³(Q/V)` equals the
cleared-denominator form `3 λ³ Q / (4 π² n³ V)`. -/
theorem card_purcell_factor {lam n Q V : ℝ} (hn : n ≠ 0) (hV : V ≠ 0) :
    PURCELL.purcellFactor lam n Q V = 3 * lam ^ 3 * Q / (4 * Real.pi ^ 2 * n ^ 3 * V) :=
  PURCELL.purcellFactor_eq hn hV

/-- **Card statement.** The enhancement scales with `Q / V`: multiplying the
quality factor by `a` and the mode volume by `b` multiplies the factor by
`a / b`. -/
theorem card_purcell_scaling (lam n Q V a b : ℝ) :
    PURCELL.purcellFactor lam n (a * Q) (b * V) =
      a / b * PURCELL.purcellFactor lam n Q V :=
  PURCELL.purcellFactor_scaling lam n Q V a b

/-- **Card statement.** Displacement from the field maximum, dipole misalignment
and spectral detuning reduce the effective enhancement below the ideal factor. -/
theorem card_effective_le_ideal {lam n Q V u c kappa delta : ℝ}
    (hF : 0 < PURCELL.purcellFactor lam n Q V) (hu : |u| ≤ 1) (hc : |c| ≤ 1)
    (hk : 0 < kappa) :
    PURCELL.effectivePurcellFactor lam n Q V u c kappa delta ≤
      PURCELL.purcellFactor lam n Q V :=
  PURCELL.effective_le_ideal hF hu hc hk

/-- **Card statement.** Spectral detuning out of the cavity linewidth lowers the
Lorentzian overlap factor below one. -/
theorem card_detuning_le_one {kappa delta : ℝ} (hk : 0 < kappa) :
    PURCELL.detuningFactor kappa delta ≤ 1 :=
  PURCELL.detuningFactor_le_one hk

end PURCELL.Card
