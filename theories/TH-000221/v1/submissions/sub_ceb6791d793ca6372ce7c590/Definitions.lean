/-
  Definitions for TH-000221: Exact Factorization of the Electron–Nuclear
  Wavefunction.

  At a fixed nuclear configuration and time, the electronic degrees of freedom
  are represented by a vector in a complex normed space `E`.  For the physical
  case `E` is the electronic `L²` space; the only structure used below is the
  norm, whose square models the electronic marginal density
  `∫ |Ψ(x,Q,t)|² dx`.  Nuclear configurations and time are collected in an
  arbitrary index type `ι`.
-/

import ChemLean.Kernel.Units
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace EXF

noncomputable section

/-- The reduced Planck constant derived from the kernel Planck constant by the
standard convention `ħ = h / (2π)`. -/
def hbar (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Electronic marginal density at a fixed nuclear configuration and time,
identified with the squared electronic norm `‖Ψ‖² = ∫ |Ψ(x)|² dx`. -/
def marginalDensity (Ψ : E) : ℝ :=
  ‖Ψ‖ ^ 2

/-- The unit complex phase `e^{i S / ħ}` of a real phase `S`. -/
def phaseFactor (hb : ℝ) (S : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((S / hb : ℝ) : ℂ))

/-- The nuclear marginal amplitude
`χ(Q,t) = e^{i S(Q,t)/ħ} [∫ |Ψ(x,Q,t)|² dx]^{1/2}`. -/
def nuclearAmplitude (hb : ℝ) (S : ℝ) (Ψ : E) : ℂ :=
  phaseFactor hb S * ((Real.sqrt (marginalDensity Ψ) : ℝ) : ℂ)

/-- The conditional electronic amplitude `Φ(x,t,Q) = Ψ(x,Q,t) / χ(Q,t)`. -/
def conditionalAmplitude (χ : ℂ) (Ψ : E) : E :=
  χ⁻¹ • Ψ

/-- The gauge action on the nuclear marginal amplitude,
`χ ↦ e^{-i θ/ħ} χ`, written for an arbitrary unit complex number `u`. -/
def gaugeAmplitude (u χ : ℂ) : ℂ :=
  u⁻¹ * χ

/-- The gauge action on the conditional electronic amplitude,
`Φ ↦ e^{i θ/ħ} Φ`, written for an arbitrary unit complex number `u`. -/
def gaugeConditional (u : ℂ) (Φ : E) : E :=
  u • Φ

variable {ι : Type*}

/-- The nuclear amplitude of an indexed family of electronic states. -/
def chi (hb : ℝ) (S : ι → ℝ) (Ψ : ι → E) (i : ι) : ℂ :=
  nuclearAmplitude hb (S i) (Ψ i)

/-- The conditional electronic amplitude of an indexed family of electronic
states.  It is normalized at every index where the electronic state is
nonzero. -/
def phi (hb : ℝ) (S : ι → ℝ) (Ψ : ι → E) (i : ι) : E :=
  conditionalAmplitude (chi hb S Ψ i) (Ψ i)

end

end EXF
