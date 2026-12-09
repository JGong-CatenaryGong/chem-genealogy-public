import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import ChemLean.Kernel.Response
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Landau–Zener transition (TH-000008): definitions

The Theory Card declares a two-level system with constant diabatic coupling `V`,
a nonzero energy-difference slope `α`, and a positive reduced Planck constant `ℏ`,
driven linearly through an avoided crossing.  The card's asymptotic result is

  `P_dia = exp (-Ξ)`   with   `Ξ = 2 π V² / (ℏ |α|)`,

and the adiabatic survival probability is *defined* as `1 - P_dia`.

The asymptotic Landau–Zener law itself is a physical input: it is the `t → ±∞`
solution of the time-dependent Schrödinger equation for the linear-sweep
Hamiltonian, which is not derived here.  It is therefore recorded as the defining
law of `LandauZenerModel.diabaticSurvival` and reported as a premise gap.
Everything proved on top of it is a mathematical consequence of that law.
-/

namespace LZ

open ChemLean.Kernel

/-- Card-declared data of the linear-sweep Landau–Zener model.

`V` is the constant diabatic coupling (energy), `α` the slope of the diabatic
energy difference with respect to time (energy / time), and `hbar` the reduced
Planck constant (action).  The card's two side conditions `α ≠ 0` and `ℏ > 0`
are explicit fields, so no assumption is hidden in a typeclass. -/
structure LandauZenerModel where
  V : ℝ
  α : ℝ
  hbar : ℝ
  α_ne : α ≠ 0
  hbar_pos : 0 < hbar
  convention : QuantityConvention := {
    symbol := "V, α, ℏ"
    unit := "coherent SI: J, J/s, J·s"
    reference := "diabatic basis; linear sweep through the avoided crossing at t = 0"
  }

namespace LandauZenerModel

/-- The linear sweep realised as the shared kernel affine-response interface:
the diabatic energy difference is the affine function of time with slope `α`
and zero intercept. -/
def sweep (M : LandauZenerModel) : AffineResponse :=
  { slope := M.α
    intercept := 0
    convention := {
      symbol := "ΔE(t)"
      unit := "J"
      reference := "diabatic energy difference E₁(t) - E₂(t); zero at the crossing t = 0" } }

/-- Diabatic energy difference `ΔE(t) = α t` along the linear sweep. -/
def diabaticGap (M : LandauZenerModel) (t : ℝ) : ℝ := M.sweep.response t

/-- The Landau–Zener exponent `Ξ = 2 π V² / (ℏ |α|)`. -/
noncomputable def exponent (M : LandauZenerModel) : ℝ :=
  2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|)

/-- Diabatic survival probability `P_dia = exp (-Ξ)`: the card's asymptotic
Landau–Zener law, taken as the defining law of the declared model. -/
noncomputable def diabaticSurvival (M : LandauZenerModel) : ℝ :=
  Real.exp (-M.exponent)

/-- Adiabatic survival probability, defined by the card as `1 - P_dia`. -/
noncomputable def adiabaticSurvival (M : LandauZenerModel) : ℝ :=
  1 - M.diabaticSurvival

/-- Replace the coupling, keeping the sweep and `ℏ`; used to probe the
strong-coupling (adiabatic) limit. -/
def withCoupling (M : LandauZenerModel) (V : ℝ) : LandauZenerModel :=
  { M with V := V }

end LandauZenerModel

/-- Reduced Planck constant obtained from the shared kernel Planck constant,
`ℏ = h / (2 π)`. -/
noncomputable def hbarOf (C : PhysicalConstants) : ℝ := C.h / (2 * Real.pi)

/-- SI dimension of the diabatic coupling `V`. -/
def couplingDimension : Dimension := Dimension.energy

/-- SI dimension of the sweep slope `α = d(ΔE)/dt`. -/
def slopeDimension : Dimension := Dimension.energy - Dimension.time

/-- SI dimension of the reduced Planck constant `ℏ`. -/
def hbarDimension : Dimension := Dimension.action

/-- SI dimension assembled from `Ξ = 2 π V² / (ℏ |α|)`. -/
def exponentDimension : Dimension :=
  couplingDimension + couplingDimension - hbarDimension - slopeDimension

end LZ