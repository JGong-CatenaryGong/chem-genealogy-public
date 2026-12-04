/-
  TH-000109 -- Maxwell Relations from Exact Differentials
  Statements.lean -- Lean 4.36.0 / mathlib v4.36.0

  The four Maxwell relations of the Theory Card, plus the interchange statement and its
  failure mode at singular points, are packaged here as `Prop`-valued definitions so that
  `Theory.lean` can state them without referring to proof terms.

  Conventions (see `report.json`): a state is a pair `x : ℝ × ℝ` of the two natural
  variables of the potential, in the order given in the docstrings of `Definitions.lean`;
  the amount of substance `n` is held fixed and does not appear as an argument.
-/
import Definitions
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

namespace MaxwellR

/-- Maxwell relation obtained from the internal energy `U(S, V)`:
    `(\partial T/\partial V)_{S,n} = -(\partial p/\partial S)_{V,n}`.
    The first coordinate of `x` is `S`, the second is `V`. -/
def MaxwellFromU (M : InternalEnergyModel) (x : ℝ × ℝ) : Prop :=
  deriv (fun V => M.T (x.1, V)) x.2 = -deriv (fun S => M.p (S, x.2)) x.1

/-- Maxwell relation obtained from the Helmholtz energy `F(T, V)`:
    `(\partial S/\partial V)_{T,n} = (\partial p/\partial T)_{V,n}`.
    The first coordinate of `x` is `T`, the second is `V`. -/
def MaxwellFromF (M : HelmholtzModel) (x : ℝ × ℝ) : Prop :=
  deriv (fun V => M.S (x.1, V)) x.2 = deriv (fun T => M.p (T, x.2)) x.1

/-- Maxwell relation obtained from the enthalpy `H(S, p)`:
    `(\partial T/\partial p)_{S,n} = (\partial V/\partial S)_{p,n}`.
    The first coordinate of `x` is `S`, the second is `p`. -/
def MaxwellFromH (M : EnthalpyModel) (x : ℝ × ℝ) : Prop :=
  deriv (fun p => M.T (x.1, p)) x.2 = deriv (fun S => M.V (S, x.2)) x.1

/-- Maxwell relation obtained from the Gibbs energy `G(T, p)`:
    `(\partial S/\partial p)_{T,n} = -(\partial V/\partial T)_{p,n}`.
    The first coordinate of `x` is `T`, the second is `p`. -/
def MaxwellFromG (M : GibbsModel) (x : ℝ × ℝ) : Prop :=
  deriv (fun p => M.S (x.1, p)) x.2 = -deriv (fun T => M.V (T, x.2)) x.1

/-- Integrability condition for a generic exact differential: the two mixed second
    partial derivatives of a potential agree at `x`. -/
def MixedPartialsInterchange (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  partial₁₂ f x = partial₂₁ f x

/-- Failure of the interchange at a point: the two mixed second partial derivatives of `f`
    differ at `x`.  This is the situation the Theory Card excludes, namely first-order
    phase transitions and other singularities where the derivatives are discontinuous. -/
def MixedPartialsFail (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  partial₁₂ f x ≠ partial₂₁ f x

/-- The generic Maxwell relation for a potential with conjugate variables:
    `(∂X/∂x₂)_{x₁} = (∂Y/∂x₁)_{x₂}`. -/
def CrossDerivativesAgree (M : ConjugatePair) (x : ℝ × ℝ) : Prop :=
  deriv (fun b => M.X (x.1, b)) x.2 = deriv (fun a => M.Y (a, x.2)) x.1

/-- The full content of the Theory Card as a single proposition: the four Maxwell
    relations, each at a state where the corresponding potential is `C²`. -/
def MaxwellRelationsStatement
    (U : InternalEnergyModel) (F : HelmholtzModel) (H : EnthalpyModel) (G : GibbsModel)
    (xU xF xH xG : ℝ × ℝ) : Prop :=
  (ContDiffAt ℝ 2 U.U xU → MaxwellFromU U xU) ∧
  (ContDiffAt ℝ 2 F.F xF → MaxwellFromF F xF) ∧
  (ContDiffAt ℝ 2 H.H xH → MaxwellFromH H xH) ∧
  (ContDiffAt ℝ 2 G.G xG → MaxwellFromG G xG)

end MaxwellR
