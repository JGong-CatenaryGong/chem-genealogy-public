/-
  Bridge definitions for the relation exploration between

    TH-000220  Vibrational Second-Order Perturbation Theory and Resonant Denominators
    TH-000241  Herzberg–Teller Non-Condon Radiative Activation of a Dark State

  Candidate space: the two accepted interfaces are compared at the level of
  one real vibrational scalar, without identifying any physical unit,
  coefficient, or ensemble.  Both artifacts contain a **second-moment
  response** of the form `coefficient × second-moment scale`:

    * left: the one-mode anharmonic zero-point part is
      `χ_rr * (1/2)²`, where `χ_rr` is the anharmonicity constant and
      `(1/2)²` is the square of the ground-state shifted quantum number
      `u = v + 1/2 = 1/2`; the accepted theorem `VPT2.oneModeModel_anharmonicZeroPoint`
      evaluates it to `a/64`, while `VPT2.oneModeModel_chiDiag` gives `a/16`;
    * right: in the Condon-dark case the pointwise radiative rate is
      `(C ‖b‖²) * Q²`; its zero-mean ensemble average is
      `(C ‖b‖²) * ∫ Q² dμ = (C ‖b‖²) * variance`.

  The shared template `secondMomentResponse` therefore records a purely
  algebraic coincidence of functional form.  It does not identify the left
  energy coefficient `χ_rr` with the right rate coefficient `C ‖b‖²`, does not
  identify the left ground-state second moment `(1/2)²` with the right
  coordinate second moment `σ²`, and does not identify the two main quantities
  with each other.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- Convention record for the formal comparison. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol :=
    "χ_rr, a, u = v + 1/2; μ(Q), b, C, Q, σ²; shared second-moment response"
  unit :=
    "left: cm⁻¹ for ω, φ, χ and G; right: coherent-SI length for Q and s⁻¹ for k_r; no numerical conversion"
  reference :=
    "no physical identification; the comparison only aligns the algebraic shape coefficient × second-moment scale"

/-- Generic quadratic response term: a coefficient `a` times a squared scalar
    `x`.  Both accepted interfaces contain exactly such a term, with
    `x = v + 1/2` on the left and `x = Q` on the right. -/
def quadraticResponse (coefficient x : ℝ) : ℝ :=
  coefficient * x ^ 2

/-- Generic second-moment response: a coefficient `a` times a second-moment
    scale `m`.  At the ground state / zero-mean ensemble average both accepted
    interfaces reduce to this shape. -/
def secondMomentResponse (coefficient moment : ℝ) : ℝ :=
  coefficient * moment

/-- Shifted vibrational quantum number `u_r = v_r + 1/2`, the scalar in which
    the compact VPT2 energy is polynomial. -/
def shiftedQuantumNumber {N : ℕ} (v : Fin N → ℕ) (r : Fin N) : ℝ :=
  (v r : ℝ) + 1 / 2

/-- Ground-state value of the left shifted quantum number, `u = 0 + 1/2`. -/
def leftGroundShiftedNumber : ℝ := 1 / 2

/-- Ground-state second moment of the left shifted quantum number,
    `(1/2)² = 1/4`. -/
def leftGroundSecondMoment : ℝ := leftGroundShiftedNumber ^ 2

/-- Right environment's mean squared coordinate, `∫ Q² dμ`.  Under the
    zero-mean hypothesis this equals `Γ.variance`; both are kept separate so
    that the relation never silently trades a second moment for a variance. -/
def rightMeanSquare (Γ : HTVIB.Environment) : ℝ :=
  ∫ q : ℝ, q ^ 2 ∂Γ.μ

/-- **Shared second-moment-response schema.**  The left one-mode anharmonic
    zero-point part is `χ_rr` times the ground-state second moment `(1/2)²`,
    and the right zero-mean mean radiative rate is `C ‖b‖²` times the
    coordinate second moment `∫ Q² dμ`. -/
def sharedSchema (a : ℝ) (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment) : Prop :=
  (VPT2.anharmonicZeroPoint (VPT2.oneModeModel a) =
      secondMomentResponse (VPT2.chiDiag (VPT2.oneModeModel a) 0)
        leftGroundSecondMoment) ∧
  (M.mu0 = 0 → Γ.mean = 0 →
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      secondMomentResponse (M.C * ‖M.b‖ ^ 2) (rightMeanSquare Γ))

/-- **Bridge premise B1 (formal schema, discharged).**  The shared
    second-moment-response schema holds, and the two interface instances are
    recorded explicitly: the left ground-state anharmonic part is `a/64`, and
    the right zero-mean mean rate is `(C ‖b‖²) * variance`.

    No coefficient or second-moment scale is identified across the two
    interfaces. -/
def bridgePremise (a : ℝ) (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment) : Prop :=
  sharedSchema a M Γ ∧
  (VPT2.anharmonicZeroPoint (VPT2.oneModeModel a) = a / 64) ∧
  (M.mu0 = 0 → Γ.mean = 0 →
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      (M.C * ‖M.b‖ ^ 2) * Γ.variance)

/-- Proposition-level statement of the formal coincidence.  It exposes the
    shared second-moment-response schema, the left zero-point formula, and the
    right ensemble instance, without identifying the two coefficients or the
    two second-moment scales. -/
def ResultStatement (a : ℝ) (M : HTVIB.Model ℝ) (Γ : HTVIB.Environment) : Prop :=
  bridgePremise a M Γ ∧
  (VPT2.zeroPointEnergy (VPT2.oneModeModel a) = 1 / 2 + a / 64)

end

end ChemRelation
