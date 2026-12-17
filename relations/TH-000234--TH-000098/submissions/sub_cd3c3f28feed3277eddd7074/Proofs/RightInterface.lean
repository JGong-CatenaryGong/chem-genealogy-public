/-
  Right interface copy for the ChemLean relation task.

  Source: theory TH-000098, version 3, submission `sub_c122910aeee5b899297a9df3`
  ("Fluorescence Anisotropy and Perrin Rotational-Diffusion Relation", ANISO).
  This file is a copy of the accepted right formalization (definitions,
  Perrin-relation theorems and concrete witnesses), with only the local
  `import` lines removed so that the declarations can be imported together
  with the left interface.  Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


/-!
# Fluorescence anisotropy and the Perrin relation

Definitions for the Perrin rotational-diffusion relation: the anisotropy
`r = (I∥ − I⊥)/(I∥ + 2I⊥)`, the fundamental anisotropy `r₀ = (3cos²β − 1)/5`,
the single-exponential rotational correlation `r(t) = r₀ exp(−t/θ)`, the
fluorescence decay `I(t) = I₀ exp(−t/τ)` and the intensity-weighted
steady-state anisotropy.

Units are recorded through the kernel `SIUnit` interface (seconds for the
lifetimes `τ`, `θ`).
-/

open MeasureTheory

namespace ANISO

/-- Steady-state anisotropy from parallel and perpendicular intensities. -/
noncomputable def anisotropy (Ipar Iperp : ℝ) : ℝ :=
  (Ipar - Iperp) / (Ipar + 2 * Iperp)

/-- Fundamental anisotropy for a fixed angle `β` between absorption and
emission dipoles. -/
noncomputable def r0 (beta : ℝ) : ℝ :=
  (3 * Real.cos beta ^ 2 - 1) / 5

/-- Single-exponential rotational correlation `r(t) = r₀ exp(−t/θ)` of an
isotropically diffusing spherical rotor. -/
noncomputable def rOfTime (r0 theta t : ℝ) : ℝ :=
  r0 * Real.exp (-(t / theta))

/-- Total single-exponential fluorescence `I(t) = I₀ exp(−t/τ)`. -/
noncomputable def fluorescence (I0 tau t : ℝ) : ℝ :=
  I0 * Real.exp (-(t / tau))

/-- Intensity-weighted steady-state anisotropy
`r̄ = ∫₀^∞ I(t) r(t) dt / ∫₀^∞ I(t) dt`. -/
noncomputable def steadyAnisotropy (I0 tau r0 theta : ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), fluorescence I0 tau t * rOfTime r0 theta t) /
    (∫ t in Set.Ioi (0 : ℝ), fluorescence I0 tau t)

/-- The rotational correlation time `θ` read in seconds through the kernel
`SIUnit.second`. -/
noncomputable def thetaInSeconds (theta : ℝ) : ℝ :=
  ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.second
    (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.second theta)

/-- The fluorescence lifetime `τ` read in seconds through the kernel
`SIUnit.second`. -/
noncomputable def tauInSeconds (tau : ℝ) : ℝ :=
  ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.second
    (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.second tau)

end ANISO


/-!
# Proofs of the Perrin anisotropy relation

Elementary Gaussian-type integrals over `(0, ∞)` give the intensity-weighted
steady-state anisotropy `r̄ = r₀/(1 + τ/θ)`.
-/

open MeasureTheory

namespace ANISO

/-- Rewrite `exp(−t/c)` as `exp((−1/c)·t)`. -/
theorem exp_neg_div_eq_exp_mul (c t : ℝ) (hc : c ≠ 0) :
    Real.exp (-(t / c)) = Real.exp ((-(1 / c)) * t) := by
  congr 1
  field_simp

/-- `∫₀^∞ exp(−t/θ) dt = θ`. -/
theorem integral_exp_decay (theta : ℝ) (h : 0 < theta) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t / theta))) = theta := by
  have ha : (-(1 / theta)) < 0 := by
    have hpos : 0 < 1 / theta := by positivity
    linarith
  have hI := integral_exp_mul_Ioi (a := -(1 / theta)) ha (0 : ℝ)
  rw [mul_zero, Real.exp_zero] at hI
  have hfun : (fun t : ℝ => Real.exp (-(t / theta))) =
      (fun t => Real.exp ((-(1 / theta)) * t)) := by
    funext t
    exact exp_neg_div_eq_exp_mul theta t (ne_of_gt h)
  rw [hfun, hI]
  field_simp

/-- `∫₀^∞ exp(−t/τ) exp(−t/θ) dt = τθ/(τ+θ)`. -/
theorem integral_two_decays (tau theta : ℝ) (ht : 0 < tau) (hθ : 0 < theta) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t / tau)) * Real.exp (-(t / theta)))
      = tau * theta / (tau + theta) := by
  have hprod : ∀ t : ℝ, Real.exp (-(t / tau)) * Real.exp (-(t / theta))
      = Real.exp ((-(1 / tau + 1 / theta)) * t) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp only [hprod]
  have ha : (-(1 / tau + 1 / theta)) < 0 := by
    have h1 : 0 < 1 / tau := by positivity
    have h2 : 0 < 1 / theta := by positivity
    linarith
  rw [integral_exp_mul_Ioi ha (0 : ℝ)]
  rw [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- Total fluorescence intensity `∫₀^∞ I(t) dt = I₀τ`. -/
theorem integral_fluorescence (I0 tau : ℝ) (h : 0 < tau) :
    (∫ t in Set.Ioi (0 : ℝ), fluorescence I0 tau t) = I0 * tau := by
  have hpt : ∀ t : ℝ, fluorescence I0 tau t = I0 * Real.exp (-(t / tau)) := by
    intro t
    unfold fluorescence
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_exp_decay tau h]

/-- Intensity-weighted numerator `∫₀^∞ I(t) r(t) dt`. -/
theorem integral_weighted (I0 tau r0 theta : ℝ) (ht : 0 < tau) (hθ : 0 < theta) :
    (∫ t in Set.Ioi (0 : ℝ), fluorescence I0 tau t * rOfTime r0 theta t)
      = I0 * r0 * (tau * theta / (tau + theta)) := by
  have hpt : ∀ t : ℝ, fluorescence I0 tau t * rOfTime r0 theta t
      = (I0 * r0) * (Real.exp (-(t / tau)) * Real.exp (-(t / theta))) := by
    intro t
    unfold fluorescence rOfTime
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_two_decays tau theta ht hθ]

/-- **Perrin relation**: the intensity-weighted steady-state anisotropy is
`r₀θ/(τ+θ)`. -/
theorem steady_perrin (I0 tau r0 theta : ℝ) (ht : 0 < tau) (hθ : 0 < theta)
    (hI0 : I0 ≠ 0) :
    steadyAnisotropy I0 tau r0 theta = r0 * theta / (tau + theta) := by
  unfold steadyAnisotropy
  rw [integral_weighted I0 tau r0 theta ht hθ, integral_fluorescence I0 tau ht]
  field_simp

/-- Perrin relation in the standard form `r̄ = r₀/(1 + τ/θ)`. -/
theorem steady_perrin_form (I0 tau r0 theta : ℝ) (ht : 0 < tau) (hθ : 0 < theta)
    (hI0 : I0 ≠ 0) :
    steadyAnisotropy I0 tau r0 theta = r0 / (1 + tau / theta) := by
  rw [steady_perrin I0 tau r0 theta ht hθ hI0]
  field_simp
  ring

/-- Reciprocal (Perrin plot) form `1/r̄ = (1/r₀)(1 + τ/θ)`. -/
theorem perrin_reciprocal (I0 tau r0 theta : ℝ) (ht : 0 < tau) (hθ : 0 < theta)
    (hI0 : I0 ≠ 0) (h0 : r0 ≠ 0) :
    1 / steadyAnisotropy I0 tau r0 theta = (1 / r0) * (1 + tau / theta) := by
  rw [steady_perrin_form I0 tau r0 theta ht hθ hI0]
  field_simp

/-- Fundamental anisotropy lies in `[−1/5, 2/5]`. -/
theorem r0_bounds (beta : ℝ) : -(1 / 5) ≤ r0 beta ∧ r0 beta ≤ 2 / 5 := by
  have h1 : 0 ≤ Real.cos beta ^ 2 := sq_nonneg _
  have h2 : Real.cos beta ^ 2 ≤ 1 := by
    nlinarith [Real.cos_sq_add_sin_sq beta, sq_nonneg (Real.sin beta)]
  unfold r0
  constructor <;> nlinarith

/-- The anisotropy `r = (I∥ − I⊥)/(I∥ + 2I⊥)` of nonnegative intensities lies
in `[−1/2, 1]`. -/
theorem anisotropy_bounds (Ipar Iperp : ℝ) (h1 : 0 ≤ Ipar) (h2 : 0 ≤ Iperp)
    (hpos : 0 < Ipar + 2 * Iperp) :
    -(1 / 2) ≤ anisotropy Ipar Iperp ∧ anisotropy Ipar Iperp ≤ 1 := by
  unfold anisotropy
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

/-- Worked example: `τ = 1`, `θ = 4`, `r₀ = 2/5` give `r̄ = 8/25`. -/
theorem witness_perrin : steadyAnisotropy 1 1 (2 / 5) 4 = 8 / 25 := by
  rw [steady_perrin 1 1 (2 / 5) 4 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The reciprocal form on the same example: `1/r̄ = 25/8`. -/
theorem witness_reciprocal : 1 / steadyAnisotropy 1 1 (2 / 5) 4 = 25 / 8 := by
  rw [witness_perrin]
  norm_num

/-- Kernel unit roundtrip: the lifetime `τ` read back from the `SIUnit.second`
interface is `τ`. -/
theorem tau_unit_roundtrip (tau : ℝ) : tauInSeconds tau = tau := by
  unfold tauInSeconds
  exact ChemLean.Kernel.SIUnit.valueIn_ofValue _ _

/-- Kernel unit roundtrip for the rotational correlation time. -/
theorem theta_unit_roundtrip (theta : ℝ) : thetaInSeconds theta = theta := by
  unfold thetaInSeconds
  exact ChemLean.Kernel.SIUnit.valueIn_ofValue _ _

end ANISO


/-!
# Statement bundle: fluorescence anisotropy and the Perrin relation
-/

namespace ANISO

/-- **Main result bundle.**

1. Perrin relation `r̄ = r₀θ/(τ+θ)` for isotropic rotational diffusion.
2. Standard form `r̄ = r₀/(1 + τ/θ)`.
3. Reciprocal form `1/r̄ = (1/r₀)(1 + τ/θ)` for `r₀ ≠ 0`.
4. Fundamental anisotropy bounds `−1/5 ≤ r₀ ≤ 2/5`.
5. Anisotropy bounds `−1/2 ≤ r ≤ 1` for nonnegative intensities. -/
theorem Result :
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho * theta / (tau + theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho / (1 + tau / theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 → rho ≠ 0 →
        1 / steadyAnisotropy I0 tau rho theta = (1 / rho) * (1 + tau / theta)) ∧
    (∀ beta : ℝ, -(1 / 5) ≤ r0 beta ∧ r0 beta ≤ 2 / 5) ∧
    (∀ (Ipar Iperp : ℝ), 0 ≤ Ipar → 0 ≤ Iperp → 0 < Ipar + 2 * Iperp →
        -(1 / 2) ≤ anisotropy Ipar Iperp ∧ anisotropy Ipar Iperp ≤ 1) :=
  ⟨steady_perrin, steady_perrin_form, perrin_reciprocal, r0_bounds, anisotropy_bounds⟩

end ANISO


/-!
# Perrin rotational-diffusion relation: entry point
-/

namespace ANISO

/-- Entry-point alias of the main statement bundle. -/
theorem Theory_result :
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho * theta / (tau + theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 →
        steadyAnisotropy I0 tau rho theta = rho / (1 + tau / theta)) ∧
    (∀ (I0 tau rho theta : ℝ), 0 < tau → 0 < theta → I0 ≠ 0 → rho ≠ 0 →
        1 / steadyAnisotropy I0 tau rho theta = (1 / rho) * (1 + tau / theta)) :=
  ⟨steady_perrin, steady_perrin_form, perrin_reciprocal⟩

end ANISO
