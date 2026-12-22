/-
  Bridge definitions for the relation exploration between

    TH-000039  Stokes Shift
    TH-000241  Herzberg–Teller Non-Condon Radiative Activation of a Dark State

  Candidate space: the two accepted interfaces are compared at the level of one
  real nuclear-coordinate-dependent scalar, without identifying any physical
  unit, coefficient, or ensemble.  Both artifacts contain a **quadratic
  response to a squared nuclear displacement**:

    * left:  S₀(q) = λ q² and S₁(q) = λ (q − 1)² + e₀₀, so the reorganization
      energy is the quadratic response `λ * 1²` at the unit displacement and
      the Stokes shift is `2 * λ * 1²`;
    * right: in the Condon-dark case `k_r(Q) = C ‖b‖² Q²`, a quadratic
      response `(C ‖b‖²) * Q²`; its zero-mean ensemble average is
      `(C ‖b‖²) * ∫ Q² dμ`, and `∫ Q² dμ = variance` under zero mean.

  The shared schema `quadraticResponse` therefore records a purely algebraic
  coincidence of functional form.  It does not identify the left's energy
  curvature `λ` with the right's rate curvature `C ‖b‖²`, does not identify the
  left's fixed unit displacement squared `1` with the right's second moment,
  and does not identify the two main quantities with each other.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- Convention record for the formal comparison. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol :=
    "λ, e₀₀, ΔE_Stokes; μ(Q), b, C, Q, variance; shared quadratic response"
  unit :=
    "left: one coherent energy unit and dimensionless q; right: coherent-SI length for Q and s⁻¹ for k_r; no numerical conversion"
  reference :=
    "no physical identification; the comparison only aligns the algebraic shape coefficient × squared displacement"

/-- Generic quadratic response: a coefficient `a` times a squared
    nuclear-displacement scale `v`.  In both accepted interfaces `v` is a
    square (`q²`, `(q − 1)²`, or `Q²`), not a displacement itself. -/
def quadraticResponse (a v : ℝ) : ℝ :=
  a * v

/-- Squared dimensionless displacement of the left coordinate `q`. -/
def leftSquaredDisplacement (q : ℝ) : ℝ :=
  q ^ 2

/-- Squared coordinate scale of the right nuclear coordinate `Q`. -/
def rightSquaredDisplacement (Q : ℝ) : ℝ :=
  Q ^ 2

/-- The left's fixed unit displacement squared, `1²`. -/
def leftUnitSquaredScale : ℝ :=
  leftSquaredDisplacement 1

/-- The right environment's mean squared displacement, `∫ Q² dμ`.  Under the
    zero-mean hypothesis this equals `Γ.variance`; both are kept separate so
    that the relation never silently trades a second moment for a variance. -/
def rightMeanSquaredDisplacement (Γ : HTVIB.Environment) : ℝ :=
  ∫ q : ℝ, rightSquaredDisplacement q ∂Γ.μ

/-- **Shared quadratic-response schema.**  Both left surfaces are quadratic
    responses in the squared displacement from their own minimum, and the
    right Condon-dark radiative rate is a quadratic response in `Q²`. -/
def quadraticResponseSchema (lam : ℝ) (M : HTVIB.Model ℝ) : Prop :=
  (∀ q : ℝ,
      StokesShift.groundSurface lam q =
        quadraticResponse lam (leftSquaredDisplacement q)) ∧
  (∀ e00 q : ℝ,
      StokesShift.excitedSurface lam e00 q =
        quadraticResponse lam (leftSquaredDisplacement (q - 1)) + e00) ∧
  (M.mu0 = 0 → ∀ Q : ℝ,
      M.radiativeRate Q =
        quadraticResponse (M.C * ‖M.b‖ ^ 2) (rightSquaredDisplacement Q))

/-- **Bridge premise B1 (formal schema, discharged).**  The shared
    quadratic-response schema holds, and the two main quantities are its scalar
    instances:

    1. `StokesShift.reorganizationEnergy = quadraticResponse λ 1`;
    2. `StokesShift.stokesShift = 2 * quadraticResponse λ 1`;
    3. the right zero-mean ensemble mean is
       `quadraticResponse (C ‖b‖²) (∫ Q² dμ)`.

    No coefficient or scale is identified across the two interfaces. -/
def bridgePremise (lam e00 : ℝ) (M : HTVIB.Model ℝ)
    (Γ : HTVIB.Environment) : Prop :=
  quadraticResponseSchema lam M ∧
  (StokesShift.reorganizationEnergy lam e00 =
    quadraticResponse lam leftUnitSquaredScale) ∧
  (StokesShift.stokesShift lam e00 =
    2 * quadraticResponse lam leftUnitSquaredScale) ∧
  (M.mu0 = 0 → Γ.mean = 0 →
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      quadraticResponse (M.C * ‖M.b‖ ^ 2)
        (rightMeanSquaredDisplacement Γ))

/-- Proposition-level statement of the formal coincidence.  It exposes the
    shared quadratic-response schema, the left Stokes-shift instance, and the
    right ensemble instance, without identifying the two coefficients or the
    two squared-displacement scales. -/
def ResultStatement (lam e00 : ℝ) (M : HTVIB.Model ℝ)
    (Γ : HTVIB.Environment) : Prop :=
  bridgePremise lam e00 M Γ ∧
  (StokesShift.stokesShift lam e00 =
    2 * quadraticResponse lam leftUnitSquaredScale) ∧
  (StokesShift.stokesShift lam e00 = 2 * lam) ∧
  (StokesShift.reorganizationEnergy lam e00 =
    quadraticResponse lam leftUnitSquaredScale) ∧
  (M.mu0 = 0 → Γ.mean = 0 →
    (∫ q : ℝ, M.radiativeRate q ∂Γ.μ) =
      (M.C * ‖M.b‖ ^ 2) * Γ.variance)

end

end ChemRelation
