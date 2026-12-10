import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import ChemLean.Kernel.Units

/-!
# PURCELL — Purcell spontaneous-emission enhancement (TH-000104)

Definitions for the ideal single-mode weak-coupling Purcell factor

  F_P = Γ_cav / Γ_0 = (3 / (4 π²)) (λ / n)³ (Q / V),

together with the dimensionless reduction factors for displacement from the
field maximum (mode-profile factor), dipole misalignment (orientation factor)
and spectral detuning (Lorentzian factor).  All quantities are real; the
cavity-emission physics is carried by the model parameters listed in
`report.json`.
-/

namespace PURCELL

/-- Ideal Purcell factor of a single resonant cavity mode:
`F_P = 3/(4π²) · (λ/n)³ · (Q/V)`, with `lam` the vacuum wavelength, `n` the
refractive index of the reference homogeneous medium, `Q` the loaded quality
factor and `V` the effective mode volume. -/
noncomputable def purcellFactor (lam n Q V : ℝ) : ℝ :=
  3 / (4 * Real.pi ^ 2) * (lam / n) ^ 3 * (Q / V)

/-- Mode-profile factor `|u(r)|²` at the emitter position, normalised so that
`u = 1` at the electric-field maximum of the mode. -/
noncomputable def modeProfileFactor (u : ℝ) : ℝ :=
  u ^ 2

/-- Orientation factor `cos²θ`, with `cosTheta` the cosine of the angle between
the transition dipole and the local electric field. -/
noncomputable def orientationFactor (cosTheta : ℝ) : ℝ :=
  cosTheta ^ 2

/-- Spectral detuning factor: the Lorentzian `1 / (1 + (2δ/κ)²)` with `kappa`
the cavity linewidth and `delta` the emitter-cavity detuning. -/
noncomputable def detuningFactor (kappa delta : ℝ) : ℝ :=
  1 / (1 + (2 * delta / kappa) ^ 2)

/-- Effective (realisable) Purcell factor: the ideal factor reduced by the
mode profile, the dipole orientation and the spectral overlap. -/
noncomputable def effectivePurcellFactor
    (lam n Q V u cosTheta kappa delta : ℝ) : ℝ :=
  purcellFactor lam n Q V * modeProfileFactor u * orientationFactor cosTheta *
    detuningFactor kappa delta

end PURCELL
