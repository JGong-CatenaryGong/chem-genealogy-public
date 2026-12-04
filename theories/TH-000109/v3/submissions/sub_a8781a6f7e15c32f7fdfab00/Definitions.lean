/-
  TH-000109 -- Maxwell Relations from Exact Differentials
  Definitions.lean -- Lean 4.36.0 / mathlib v4.36.0

  The Theory Card states that Maxwell relations are the integrability conditions of
  thermodynamic state functions: equality of mixed second partial derivatives turns
  derivatives that are hard to measure (entropy changes with volume or pressure) into
  derivatives of an equation of state.

  The card does not supply the identification of the conjugate variables with partial
  derivatives of the potentials (`dU = T dS - p dV` and its Legendre partners).  Those
  identifications are therefore carried as *explicit fields* of the model structures
  below, not hidden inside a definition, and are reported in `report.json.premise_gaps`.

  Partial derivatives are the classical iterated one-variable derivatives of slices
  (via `deriv`), so that the definitions remain meaningful at points where the potential
  is not `C²` -- exactly the situation the card excludes from the interchange argument.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section

namespace MaxwellR

/-! ### Classical partial derivatives of a function of two real variables -/

/-- First partial derivative of `f` at `x`: the one-variable derivative of the slice
    `s ↦ f (s, x.2)` at `x.1`, i.e. `∂f/∂x₁` with the second variable held fixed. -/
def pderiv₁ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s => f (s, x.2)) x.1

/-- Second partial derivative of `f` at `x`: the one-variable derivative of the slice
    `t ↦ f (x.1, t)` at `x.2`, i.e. `∂f/∂x₂` with the first variable held fixed. -/
def pderiv₂ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t => f (x.1, t)) x.2

/-- Mixed second derivative `∂²f/∂x₂∂x₁`: differentiate `∂f/∂x₁` once more in `x₂`. -/
def partial₁₂ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t => pderiv₁ f (x.1, t)) x.2

/-- Mixed second derivative `∂²f/∂x₁∂x₂`: differentiate `∂f/∂x₂` once more in `x₁`. -/
def partial₂₁ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s => pderiv₂ f (s, x.2)) x.1

/-! ### Thermodynamic potentials with explicitly declared conjugate variables

Each potential is a function of its two natural variables at fixed amount of substance `n`;
`n` is held constant throughout and is therefore not an argument of the potential. -/

/-- Internal energy `U(S, V)` together with its conjugate variables temperature `T` and
    pressure `p`.  The fields `T_eq` and `p_eq` are the exact-differential bridge premises
    `T = (∂U/∂S)_V` and `p = -(∂U/∂V)_S`; they are stated as fields, not baked into a
    definition, so that the Maxwell relation derived from them is conditional on them. -/
structure InternalEnergyModel where
  /-- Internal energy as a function of entropy (first coordinate) and volume (second). -/
  U : ℝ × ℝ → ℝ
  /-- Temperature read off from `U`. -/
  T : ℝ × ℝ → ℝ
  /-- Pressure read off from `U`. -/
  p : ℝ × ℝ → ℝ
  T_eq : ∀ x, T x = pderiv₁ U x
  p_eq : ∀ x, p x = -pderiv₂ U x

/-- Canonical instantiation: every potential `U` yields an `InternalEnergyModel` whose
    conjugate variables are defined by the partial derivatives of `U`.  This shows that
    the structure carries no assumption beyond the exact-differential identification. -/
def InternalEnergyModel.ofPotential (U : ℝ × ℝ → ℝ) : InternalEnergyModel where
  U := U
  T := pderiv₁ U
  p := fun x => -pderiv₂ U x
  T_eq := fun _ => rfl
  p_eq := fun _ => rfl

/-- Helmholtz energy `F(T, V)` together with entropy `S` and pressure `p`, with the
    bridge premises `S = -(∂F/∂T)_V` and `p = -(∂F/∂V)_T`. -/
structure HelmholtzModel where
  /-- Helmholtz energy as a function of temperature (first) and volume (second). -/
  F : ℝ × ℝ → ℝ
  /-- Entropy read off from `F`. -/
  S : ℝ × ℝ → ℝ
  /-- Pressure read off from `F`. -/
  p : ℝ × ℝ → ℝ
  S_eq : ∀ x, S x = -pderiv₁ F x
  p_eq : ∀ x, p x = -pderiv₂ F x

/-- Canonical instantiation of `HelmholtzModel`. -/
def HelmholtzModel.ofPotential (F : ℝ × ℝ → ℝ) : HelmholtzModel where
  F := F
  S := fun x => -pderiv₁ F x
  p := fun x => -pderiv₂ F x
  S_eq := fun _ => rfl
  p_eq := fun _ => rfl

/-- Enthalpy `H(S, p)` together with temperature `T` and volume `V`, with the bridge
    premises `T = (∂H/∂S)_p` and `V = (∂H/∂p)_S`. -/
structure EnthalpyModel where
  /-- Enthalpy as a function of entropy (first) and pressure (second). -/
  H : ℝ × ℝ → ℝ
  /-- Temperature read off from `H`. -/
  T : ℝ × ℝ → ℝ
  /-- Volume read off from `H`. -/
  V : ℝ × ℝ → ℝ
  T_eq : ∀ x, T x = pderiv₁ H x
  V_eq : ∀ x, V x = pderiv₂ H x

/-- Canonical instantiation of `EnthalpyModel`. -/
def EnthalpyModel.ofPotential (H : ℝ × ℝ → ℝ) : EnthalpyModel where
  H := H
  T := pderiv₁ H
  V := pderiv₂ H
  T_eq := fun _ => rfl
  V_eq := fun _ => rfl

/-- Gibbs energy `G(T, p)` together with entropy `S` and volume `V`, with the bridge
    premises `S = -(∂G/∂T)_p` and `V = (∂G/∂p)_T`. -/
structure GibbsModel where
  /-- Gibbs energy as a function of temperature (first) and pressure (second). -/
  G : ℝ × ℝ → ℝ
  /-- Entropy read off from `G`. -/
  S : ℝ × ℝ → ℝ
  /-- Volume read off from `G`. -/
  V : ℝ × ℝ → ℝ
  S_eq : ∀ x, S x = -pderiv₁ G x
  V_eq : ∀ x, V x = pderiv₂ G x

/-- Canonical instantiation of `GibbsModel`. -/
def GibbsModel.ofPotential (G : ℝ × ℝ → ℝ) : GibbsModel where
  G := G
  S := fun x => -pderiv₁ G x
  V := pderiv₂ G
  S_eq := fun _ => rfl
  V_eq := fun _ => rfl

/-- Generic exact-differential interface: a potential `Φ` of two natural variables together
    with the two conjugate quantities `X` and `Y` read off as its partial derivatives.
    Equality of the cross derivatives of `X` and `Y` is the integrability condition. -/
structure ConjugatePair where
  /-- The potential as a function of its two natural variables. -/
  Φ : ℝ × ℝ → ℝ
  /-- The quantity conjugate to the first natural variable. -/
  X : ℝ × ℝ → ℝ
  /-- The quantity conjugate to the second natural variable. -/
  Y : ℝ × ℝ → ℝ
  X_eq : ∀ x, X x = pderiv₁ Φ x
  Y_eq : ∀ x, Y x = pderiv₂ Φ x

/-- Canonical instantiation of `ConjugatePair`. -/
def ConjugatePair.ofPotential (Φ : ℝ × ℝ → ℝ) : ConjugatePair where
  Φ := Φ
  X := pderiv₁ Φ
  Y := pderiv₂ Φ
  X_eq := fun _ => rfl
  Y_eq := fun _ => rfl

end MaxwellR
