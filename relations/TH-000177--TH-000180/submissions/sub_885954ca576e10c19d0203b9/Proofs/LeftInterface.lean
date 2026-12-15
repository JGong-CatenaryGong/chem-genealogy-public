/-
Interface copy — LEFT theory.

Source: TH-000177 "Maxwell–Boltzmann Speed Distribution and Moment Ordering"
(abbrev MBD), theory_version = 1, submission_id = sub_46054f9c3275c21ce3a71cf9,
repo_commit = 50e47f7d41cf8a8d89b4ecf3173a96085eddb0be,
repo_path = theories/TH-000177/v1/submissions/sub_46054f9c3275c21ce3a71cf9.

Verbatim concatenation of the accepted artifact's `Definitions.lean`, `Proofs.lean`,
`Statements.lean` and `Theory.lean` (in dependency order); only the local `import`
lines were hoisted to the top, no declaration name or signature is changed and no
proof is edited.
-/

import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Sqrt

/- ===== verbatim copy: left artifact `Definitions.lean` ===== -/
/-
Maxwell–Boltzmann speed distribution and moment ordering — definitions.

Reference (theory card TH-000177): OpenStax, *University Physics Volume 2*,
Section 2.4 "Distribution of Molecular Speeds" (Eqs. 2.15–2.17): normalization,
mean speed, rms speed and most probable speed.

Notation.  For a classical non-relativistic ideal gas at equilibrium with
molecular mass `m > 0` (kg), Boltzmann constant `k_B > 0` (J/K) and temperature
`T > 0` (K) we write `a = m / (2 k_B T)` for the inverse variance parameter of a
single Cartesian velocity component (unit `s² m⁻²`).  Then

  `f(v) = 4π (a/π)^{3/2} v² exp(-a v²)`   (unit `s m⁻¹`, `v ≥ 0` in `m s⁻¹`)

is the scalar speed density, while `g(x) = √(a/π) exp(-a x²)` is the density of
one Cartesian velocity component (unit `s m⁻¹`, `x ∈ ℝ`).  The `v²` factor and
the solid-angle factor `4π` belong to the scalar speed density only.
-/

namespace ChemLean.MBD

open ChemLean.Kernel Real

noncomputable section

/-! ## Parameters -/

/-- Maxwell–Boltzmann inverse-variance parameter `a = m / (2 k_B T)` of a single
Cartesian velocity component; SI unit `s² m⁻²`.  The combination `a v²` is
dimensionless for a speed `v`. -/
def mbParameter (kB m T : ℝ) : ℝ := m / (2 * kB * T)

/-! ## Densities -/

/-- Scalar Maxwell–Boltzmann speed density in terms of the inverse-variance
parameter `a > 0`:
`f(v) = 4π (a/π)^{3/2} v² exp(-a v²)`, a probability density in `v ≥ 0`
(unit `s m⁻¹`). -/
def speedDensity (a v : ℝ) : ℝ :=
  4 * π * (a / π) ^ (3 / 2 : ℝ) * v ^ 2 * exp (-(a * v ^ 2))

/-- Scalar Maxwell–Boltzmann speed density in terms of mass `m`, Boltzmann
constant `k_B` and temperature `T`:
`f(v) = 4π [m/(2π k_B T)]^{3/2} v² exp(-m v²/(2 k_B T))`. -/
def speedDensityMT (kB m T v : ℝ) : ℝ := speedDensity (mbParameter kB m T) v

/-- Density of a single Cartesian velocity component,
`g(x) = √(a/π) exp(-a x²)`, a probability density on `x ∈ ℝ` (unit `s m⁻¹`).
It carries no `v²` factor. -/
def componentDensity (a x : ℝ) : ℝ := sqrt (a / π) * exp (-(a * x ^ 2))

/-- Radial (per-unit-volume) factor of the three-dimensional isotropic
Maxwell–Boltzmann velocity density at radius `v`, `(a/π)^{3/2} exp(-a v²)`.
The speed density is this factor times the shell factor `4π v²`. -/
def radialDensity (a v : ℝ) : ℝ := (a / π) ^ (3 / 2 : ℝ) * exp (-(a * v ^ 2))

/-- Solid-angle shell factor `4π v²` that converts the radial density into the
scalar speed density. -/
def shellFactor (v : ℝ) : ℝ := 4 * π * v ^ 2

/-! ## Characteristic speeds -/

/-- Most probable speed `v_mp = √(2 k_B T / m)`, the unique mode of `f`. -/
def mostProbableSpeed (kB m T : ℝ) : ℝ := sqrt (2 * kB * T / m)

/-- Mean speed `v̄ = √(8 k_B T / (π m))`, the first moment of `f`. -/
def meanSpeed (kB m T : ℝ) : ℝ := sqrt (8 * kB * T / (π * m))

/-- Root-mean-square speed `v_rms = √(3 k_B T / m)`, the square root of the
second moment of `f`. -/
def rmsSpeed (kB m T : ℝ) : ℝ := sqrt (3 * kB * T / m)

/-- Mode of the speed density written through `a = m/(2 k_B T)`: `a^{-1/2}`. -/
def modeSpeedA (a : ℝ) : ℝ := 1 / sqrt a

/-- Mean speed written through `a = m/(2 k_B T)`: `√(4/(π a))`. -/
def meanSpeedA (a : ℝ) : ℝ := sqrt (4 / (π * a))

/-- Root-mean-square speed written through `a = m/(2 k_B T)`: `√(3/(2 a))`. -/
def rmsSpeedA (a : ℝ) : ℝ := sqrt (3 / (2 * a))

/-! ## SI dimension bookkeeping -/

/-- Dimension of a speed: `L·T⁻¹` (`m s⁻¹`). -/
def speedDimension : Dimension := Dimension.velocity

/-- Dimension of a probability density in speed: `T·L⁻¹` (`s m⁻¹`). -/
def speedDensityDimension : Dimension := Dimension.time - Dimension.length

/-- Dimension of the shell factor `4π v²`: `L²` (`m²`). -/
def shellFactorDimension : Dimension := Dimension.volume

end

end ChemLean.MBD

/- ===== verbatim copy: left artifact `Proofs.lean` ===== -/
/-
Maxwell–Boltzmann speed distribution — auxiliary lemmas and their proofs.

Mathematical content:
* the three Gaussian-type half-line integrals
  `∫₀^∞ vⁿ exp(-a v²) dv` for `n = 2, 3, 4`, obtained from the Gamma integral
  `integral_rpow_mul_exp_neg_mul_rpow` with `p = 2`;
* the normalization `∫₀^∞ f = 1`, the first moment `∫₀^∞ v f = 2/√(π a)` and the
  second moment `∫₀^∞ v² f = 3/(2a)`;
* the elementary inequality `u exp(-u) ≤ exp(-1)` (with strictness away from
  `u = 1`) which yields the unique interior maximum of `f` at `v = a^{-1/2}`;
* the strict ordering `a^{-1/2} < √(4/(πa)) < √(3/(2a))` using `π < 4` and `3 < π`;
* the change of variables `a = m/(2 k_B T)` relating the `a`-parametrisation to
  the mass/temperature form of the theory card.
-/

set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ChemLean.MBD

open Real MeasureTheory
open ChemLean.Kernel

noncomputable section

/-! ## Gamma values -/

theorem Gamma_three_halves : Gamma (3 / 2 : ℝ) = sqrt π / 2 := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] at h
  rw [h, Real.Gamma_one_half_eq]
  ring

theorem Gamma_five_halves : Gamma (5 / 2 : ℝ) = 3 * sqrt π / 4 := by
  have h := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num] at h
  rw [h, Gamma_three_halves]
  ring

theorem Gamma_two : Gamma (2 : ℝ) = 1 := by
  have h := Real.Gamma_nat_eq_factorial 1
  simpa using h

/-! ## Half-line Gaussian moments -/

/-- `∫₀^∞ vⁿ exp(-a v²) dv = a^{-(n+1)/2} · (1/2) · Γ((n+1)/2)` for `a > 0`. -/
theorem integral_pow_mul_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ n * exp (-(a * v ^ 2)) =
      a ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Gamma (((n : ℝ) + 1) / 2) := by
  have hn : -1 < (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) (b := a)
    (by norm_num) hn ha
  simpa [Real.rpow_natCast, Real.rpow_two] using h

/-- `∫₀^∞ v² exp(-a v²) dv = √π / (4 a^{3/2})`. -/
theorem integral_vsq_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * exp (-(a * v ^ 2)) =
      sqrt π / (4 * a ^ (3 / 2 : ℝ)) := by
  have h := integral_pow_mul_exp_neg_mul_sq a ha 2
  have h1 : -(((2 : ℕ) : ℝ) + 1) / 2 = -(3 / 2 : ℝ) := by norm_num
  have h2 : (((2 : ℕ) : ℝ) + 1) / 2 = (3 / 2 : ℝ) := by norm_num
  rw [h, h1, h2, Gamma_three_halves, Real.rpow_neg ha.le]
  have hpos : a ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp
  norm_num

/-- `∫₀^∞ v³ exp(-a v²) dv = 1/(2a²)`. -/
theorem integral_v_cubed_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 3 * exp (-(a * v ^ 2)) = 1 / (2 * a ^ 2) := by
  have h := integral_pow_mul_exp_neg_mul_sq a ha 3
  have h1 : -(((3 : ℕ) : ℝ) + 1) / 2 = (-2 : ℝ) := by norm_num
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = (2 : ℝ) := by norm_num
  rw [h, h1, h2, Gamma_two, Real.rpow_neg ha.le, Real.rpow_two]
  have hpos : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  field_simp

/-- `∫₀^∞ v⁴ exp(-a v²) dv = 3√π / (8 a^{5/2})`. -/
theorem integral_v_fourth_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 4 * exp (-(a * v ^ 2)) =
      3 * sqrt π / (8 * a ^ (5 / 2 : ℝ)) := by
  have h := integral_pow_mul_exp_neg_mul_sq a ha 4
  have h1 : -(((4 : ℕ) : ℝ) + 1) / 2 = -(5 / 2 : ℝ) := by norm_num
  have h2 : (((4 : ℕ) : ℝ) + 1) / 2 = (5 / 2 : ℝ) := by norm_num
  rw [h, h1, h2, Gamma_five_halves, Real.rpow_neg ha.le]
  have hpos : a ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp
  norm_num

/-! ## Elementary `u exp(-u)` bound -/

/-- For `u ≥ 0`: `u exp(-u) ≤ exp(-1)`. -/
theorem mul_exp_neg_le_exp_neg_one {u : ℝ} (hu : 0 ≤ u) :
    u * exp (-u) ≤ exp (-1) := by
  have h := Real.add_one_le_exp (u - 1)
  have h' : u ≤ exp (u - 1) := by
    have h2 : u - 1 + 1 = u := by ring
    rwa [h2] at h
  have hmul := mul_le_mul_of_nonneg_right h' (le_of_lt (Real.exp_pos (-u)))
  calc u * exp (-u) ≤ exp (u - 1) * exp (-u) := hmul
    _ = exp (-1) := by
        rw [← Real.exp_add]
        ring_nf

/-- For `u ≥ 0`, `u ≠ 1`: `u exp(-u) < exp(-1)`. -/
theorem mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : 0 ≤ u) (hne : u ≠ 1) :
    u * exp (-u) < exp (-1) := by
  have ht : u - 1 ≠ 0 := sub_ne_zero.mpr hne
  have h := Real.add_one_lt_exp ht
  have h' : u < exp (u - 1) := by
    have h2 : u - 1 + 1 = u := by ring
    rwa [h2] at h
  have hmul := mul_lt_mul_of_pos_right h' (Real.exp_pos (-u))
  calc u * exp (-u) < exp (u - 1) * exp (-u) := hmul
    _ = exp (-1) := by
        rw [← Real.exp_add]
        ring_nf

/-- If `u ≥ 0` and `u exp(-u) = exp(-1)` then `u = 1`. -/
theorem eq_one_of_mul_exp_neg_eq {u : ℝ} (hu : 0 ≤ u)
    (h : u * exp (-u) = exp (-1)) : u = 1 := by
  by_contra hne
  exact absurd h (ne_of_lt (mul_exp_neg_lt_exp_neg_one hu hne))

/-! ## Square-root rewriting of the `3/2` and `5/2` powers -/

theorem rpow_three_halves_eq (x : ℝ) (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.rpow_div_two_eq_sqrt (1 : ℝ) hx.le, Real.rpow_one]

theorem rpow_five_halves_eq (x : ℝ) (hx : 0 < x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_two,
    Real.rpow_div_two_eq_sqrt (1 : ℝ) hx.le, Real.rpow_one]

theorem pi_rpow_three_halves : π ^ (3 / 2 : ℝ) = π * sqrt π :=
  rpow_three_halves_eq π Real.pi_pos

/-! ## Density: pointwise algebra -/

theorem speedDensity_eq_const_mul (a v : ℝ) (ha : a ≠ 0) :
    speedDensity a v =
      (4 * π * (a / π) ^ (3 / 2 : ℝ) / a) * ((a * v ^ 2) * exp (-(a * v ^ 2))) := by
  unfold speedDensity
  field_simp

theorem speedDensity_nonneg (a v : ℝ) (ha : 0 < a) (hv : 0 ≤ v) : 0 ≤ speedDensity a v := by
  unfold speedDensity
  positivity

theorem speedDensity_pos (a v : ℝ) (ha : 0 < a) (hv : 0 < v) : 0 < speedDensity a v := by
  unfold speedDensity
  positivity

theorem speedDensity_zero (a : ℝ) : speedDensity a 0 = 0 := by
  unfold speedDensity
  simp

theorem speedDensity_eq_shell_mul_radial (a v : ℝ) :
    speedDensity a v = shellFactor v * radialDensity a v := by
  unfold speedDensity shellFactor radialDensity
  ring

/-! ## Density: the three integral evaluations -/

theorem integral_speedDensity_eq_one (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), speedDensity a v = 1 := by
  have h2 := integral_vsq_exp_neg_mul_sq a ha
  have hkey : (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (sqrt π / (4 * a ^ (3 / 2 : ℝ))) = 1 := by
    rw [Real.div_rpow ha.le Real.pi_pos.le, pi_rpow_three_halves, rpow_three_halves_eq a ha]
    have hsa : sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsp : sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  calc ∫ v in Set.Ioi (0 : ℝ), speedDensity a v
      = ∫ v in Set.Ioi (0 : ℝ),
          (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (v ^ 2 * exp (-(a * v ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
        simp only [speedDensity]
        ring
    _ = (4 * π * (a / π) ^ (3 / 2 : ℝ)) *
          ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * exp (-(a * v ^ 2)) := by
        rw [integral_const_mul]
    _ = (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (sqrt π / (4 * a ^ (3 / 2 : ℝ))) := by rw [h2]
    _ = 1 := hkey

theorem integral_v_mul_speedDensity (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), v * speedDensity a v = 2 / sqrt (π * a) := by
  have h3 := integral_v_cubed_exp_neg_mul_sq a ha
  have hkey : (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (1 / (2 * a ^ 2)) = 2 / sqrt (π * a) := by
    rw [Real.div_rpow ha.le Real.pi_pos.le, pi_rpow_three_halves, rpow_three_halves_eq a ha,
      Real.sqrt_mul Real.pi_pos.le]
    have hsa : sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsp : sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
    rw [Real.sq_sqrt ha.le]
    ring
  calc ∫ v in Set.Ioi (0 : ℝ), v * speedDensity a v
      = ∫ v in Set.Ioi (0 : ℝ),
          (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (v ^ 3 * exp (-(a * v ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
        simp only [speedDensity]
        ring
    _ = (4 * π * (a / π) ^ (3 / 2 : ℝ)) *
          ∫ v in Set.Ioi (0 : ℝ), v ^ 3 * exp (-(a * v ^ 2)) := by
        rw [integral_const_mul]
    _ = (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (1 / (2 * a ^ 2)) := by rw [h3]
    _ = 2 / sqrt (π * a) := hkey

theorem integral_vsq_mul_speedDensity (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * speedDensity a v = 3 / (2 * a) := by
  have h4 := integral_v_fourth_exp_neg_mul_sq a ha
  have hkey : (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (3 * sqrt π / (8 * a ^ (5 / 2 : ℝ))) =
      3 / (2 * a) := by
    rw [Real.div_rpow ha.le Real.pi_pos.le, pi_rpow_three_halves, rpow_three_halves_eq a ha,
      rpow_five_halves_eq a ha]
    have hsa : sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsp : sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
    ring
  calc ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * speedDensity a v
      = ∫ v in Set.Ioi (0 : ℝ),
          (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (v ^ 4 * exp (-(a * v ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
        simp only [speedDensity]
        ring
    _ = (4 * π * (a / π) ^ (3 / 2 : ℝ)) *
          ∫ v in Set.Ioi (0 : ℝ), v ^ 4 * exp (-(a * v ^ 2)) := by
        rw [integral_const_mul]
    _ = (4 * π * (a / π) ^ (3 / 2 : ℝ)) * (3 * sqrt π / (8 * a ^ (5 / 2 : ℝ))) := by rw [h4]
    _ = 3 / (2 * a) := hkey

/-- The mean speed in the `a`-parametrisation equals `2/√(π a)`. -/
theorem meanSpeedA_eq_two_div (a : ℝ) (ha : 0 < a) :
    meanSpeedA a = 2 / sqrt (π * a) := by
  unfold meanSpeedA
  have h1 : (0 : ℝ) ≤ 2 / sqrt (π * a) := by positivity
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) h1).mp ?_
  rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  have hsa : sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsp : sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  try ring

/-! ## The unique interior maximum -/

theorem modeSpeedA_pos (a : ℝ) (ha : 0 < a) : 0 < modeSpeedA a := by
  unfold modeSpeedA
  positivity

theorem modeSpeedA_sq (a : ℝ) (ha : 0 < a) : a * (modeSpeedA a) ^ 2 = 1 := by
  unfold modeSpeedA
  rw [div_pow, one_pow, Real.sq_sqrt ha.le]
  field_simp

theorem speedDensity_le_mode (a : ℝ) (ha : 0 < a) (v : ℝ) (hv : 0 ≤ v) :
    speedDensity a v ≤ speedDensity a (modeSpeedA a) := by
  have hK : 0 ≤ 4 * π * (a / π) ^ (3 / 2 : ℝ) / a := by positivity
  have hu : 0 ≤ a * v ^ 2 := by positivity
  have hb := mul_exp_neg_le_exp_neg_one hu
  rw [speedDensity_eq_const_mul a v ha.ne', speedDensity_eq_const_mul a (modeSpeedA a) ha.ne',
    modeSpeedA_sq a ha, one_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hb) hK

theorem speedDensity_lt_mode (a : ℝ) (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v)
    (hne : v ≠ modeSpeedA a) : speedDensity a v < speedDensity a (modeSpeedA a) := by
  have hK : 0 < 4 * π * (a / π) ^ (3 / 2 : ℝ) / a := by positivity
  have hu : 0 ≤ a * v ^ 2 := by positivity
  have hu_ne : a * v ^ 2 ≠ 1 := by
    intro h
    apply hne
    have hv2 : v ^ 2 = 1 / a := by
      rw [eq_div_iff ha.ne']
      nlinarith [h]
    have hvsqrt : v = sqrt (v ^ 2) := (Real.sqrt_sq hv).symm
    rw [hvsqrt, hv2]
    unfold modeSpeedA
    simp only [one_div, Real.sqrt_inv]
  have hb := mul_exp_neg_lt_exp_neg_one hu hu_ne
  rw [speedDensity_eq_const_mul a v ha.ne', speedDensity_eq_const_mul a (modeSpeedA a) ha.ne',
    modeSpeedA_sq a ha, one_mul]
  exact mul_lt_mul_of_pos_left (by simpa using hb) hK

/-- The mode `a^{-1/2}` is a maximum of the speed density on `(0, ∞)`. -/
theorem speedDensity_isMaxOn (a : ℝ) (ha : 0 < a) :
    IsMaxOn (speedDensity a) (Set.Ioi 0) (modeSpeedA a) := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  intro v hv
  exact speedDensity_le_mode a ha v (le_of_lt hv)

/-- The maximum of the speed density on `(0, ∞)` is attained only at `a^{-1/2}`. -/
theorem speedDensity_mode_unique (a : ℝ) (ha : 0 < a) {v : ℝ} (hv : 0 < v)
    (h : speedDensity a v = speedDensity a (modeSpeedA a)) : v = modeSpeedA a := by
  by_contra hne
  have := speedDensity_lt_mode a ha (le_of_lt hv) hne
  linarith

/-! ## Ordering of the three characteristic speeds -/

theorem modeSpeedA_lt_meanSpeedA (a : ℝ) (ha : 0 < a) :
    modeSpeedA a < meanSpeedA a := by
  have h1 : modeSpeedA a = sqrt (1 / a) := by
    unfold modeSpeedA
    simp only [one_div, Real.sqrt_inv]
  rw [h1]
  unfold meanSpeedA
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < π * a)]
  field_simp
  nlinarith [Real.pi_lt_four]

theorem meanSpeedA_lt_rmsSpeedA (a : ℝ) (ha : 0 < a) :
    meanSpeedA a < rmsSpeedA a := by
  unfold meanSpeedA rmsSpeedA
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < π * a)]
  field_simp
  nlinarith [Real.pi_gt_three]

theorem speedOrderingA (a : ℝ) (ha : 0 < a) :
    modeSpeedA a < meanSpeedA a ∧ meanSpeedA a < rmsSpeedA a :=
  ⟨modeSpeedA_lt_meanSpeedA a ha, meanSpeedA_lt_rmsSpeedA a ha⟩

/-! ## Change of variables `a = m/(2 k_B T)` -/

theorem mbParameter_pos (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    0 < mbParameter kB m T := by
  unfold mbParameter
  positivity

theorem mostProbableSpeed_eq_modeSpeedA (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m)
    (hT : 0 < T) : mostProbableSpeed kB m T = modeSpeedA (mbParameter kB m T) := by
  unfold mostProbableSpeed modeSpeedA mbParameter
  have h : 2 * kB * T / m = (m / (2 * kB * T))⁻¹ := by
    field_simp
  rw [h, Real.sqrt_inv, one_div]

theorem meanSpeed_eq_meanSpeedA (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    meanSpeed kB m T = meanSpeedA (mbParameter kB m T) := by
  unfold meanSpeed meanSpeedA mbParameter
  congr 1
  field_simp
  try norm_num

theorem rmsSpeed_eq_rmsSpeedA (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    rmsSpeed kB m T = rmsSpeedA (mbParameter kB m T) := by
  unfold rmsSpeed rmsSpeedA mbParameter
  congr 1
  field_simp
  try norm_num

/-- The card's explicit mass/temperature form of the density. -/
theorem speedDensityMT_eq_card (kB m T v : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    speedDensityMT kB m T v =
      4 * π * (m / (2 * π * kB * T)) ^ (3 / 2 : ℝ) * v ^ 2 *
        exp (-(m * v ^ 2 / (2 * kB * T))) := by
  unfold speedDensityMT speedDensity mbParameter
  have h1 : m / (2 * kB * T) / π = m / (2 * π * kB * T) := by
    field_simp
  have h2 : m / (2 * kB * T) * v ^ 2 = m * v ^ 2 / (2 * kB * T) := by
    field_simp
  rw [h1, h2]

/-! ## The single Cartesian component: no `v²` factor -/

theorem componentDensity_integral_eq_one (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, componentDensity a x = 1 := by
  unfold componentDensity
  rw [integral_const_mul]
  have hg : ∫ x : ℝ, exp (-(a * x ^ 2)) = sqrt (π / a) := by
    simpa [neg_mul] using integral_gaussian a
  rw [hg, ← Real.sqrt_mul (by positivity)]
  have h : a / π * (π / a) = 1 := by
    field_simp
  rw [h, Real.sqrt_one]

theorem componentDensity_pos (a x : ℝ) (ha : 0 < a) : 0 < componentDensity a x := by
  unfold componentDensity
  positivity

/-! ## Dimension bookkeeping -/

/-- The dimensions of the speed density and of the speed multiply to the
dimensionless unit: `f(v) dv` is a probability. -/
theorem speedDensityDimension_add_velocity :
    speedDensityDimension + speedDimension = 0 := by
  decide

/-- The shell factor `4π v²` has the dimension of an area, as required by the
solid-angle interpretation of `f = 4π v² · (radial density)`. -/
theorem shellFactorDimension_eq : shellFactorDimension = Dimension.volume := rfl

end

end ChemLean.MBD

/- ===== verbatim copy: left artifact `Statements.lean` ===== -/
/-
Maxwell–Boltzmann speed distribution — main theorems.

The theory card (TH-000177) asserts, for a classical non-relativistic ideal gas
at equilibrium with molecular mass `m > 0`, temperature `T > 0` and Boltzmann
constant `k_B`:

1. normalization:  `∫₀^∞ f(v) dv = 1`;
2. unique interior maximum at `v_mp = √(2 k_B T / m)`;
3. first moment:  `v̄ = ∫₀^∞ v f(v) dv = √(8 k_B T / (π m))`;
4. second moment: `v_rms = (∫₀^∞ v² f(v) dv)^{1/2} = √(3 k_B T / m)`;
5. the strict ordering `v_mp < v̄ < v_rms`;
6. the `v²` factor belongs to the scalar speed density only, not to a single
   Cartesian velocity component.

Theorems 1–5 are stated both through the inverse-variance parameter
`a = m/(2 k_B T)` and in the physical variables `(k_B, m, T)` of the card;
item 6 is formalised as the shell-factor identity `f = 4π v² · g₃` together with
the normalization of the single-component density `g` and the vanishing of `f`
at zero speed.
-/

set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ChemLean.MBD

open Real MeasureTheory
open ChemLean.Kernel

noncomputable section

/-! ## Normalization -/

/-- **Normalization in the `a`-parametrisation**: `∫₀^∞ f(v) dv = 1`. -/
theorem speedDensity_normalization (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), speedDensity a v = 1 :=
  integral_speedDensity_eq_one a ha

/-- **Normalization in the physical variables**: `∫₀^∞ f(v) dv = 1` for
`k_B > 0`, `m > 0`, `T > 0`. -/
theorem speedDensityMT_normalization (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m)
    (hT : 0 < T) : ∫ v in Set.Ioi (0 : ℝ), speedDensityMT kB m T v = 1 := by
  unfold speedDensityMT
  exact integral_speedDensity_eq_one _ (mbParameter_pos kB m T hkB hm hT)

/-! ## The unique interior maximum -/

/-- **Unique interior maximum (a-parametrisation)**: the speed density attains
its maximum on `(0, ∞)` at `v_mp = a^{-1/2}`, which is an interior point, and
the maximum point is unique. -/
theorem speedDensity_unique_max (a : ℝ) (ha : 0 < a) :
    IsMaxOn (speedDensity a) (Set.Ioi 0) (modeSpeedA a) ∧ modeSpeedA a ∈ Set.Ioi (0 : ℝ) ∧
      (∀ v ∈ Set.Ioi (0 : ℝ),
        speedDensity a v = speedDensity a (modeSpeedA a) → v = modeSpeedA a) :=
  ⟨speedDensity_isMaxOn a ha, modeSpeedA_pos a ha,
    fun v hv h => speedDensity_mode_unique a ha hv h⟩

/-- **Unique interior maximum in the physical variables**: the maximum of `f` on
`(0, ∞)` is attained exactly at the most probable speed
`v_mp = √(2 k_B T / m)`. -/
theorem speedDensityMT_unique_mode (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    IsMaxOn (speedDensityMT kB m T) (Set.Ioi 0) (mostProbableSpeed kB m T) ∧
      mostProbableSpeed kB m T ∈ Set.Ioi (0 : ℝ) ∧
      (∀ v ∈ Set.Ioi (0 : ℝ),
        speedDensityMT kB m T v = speedDensityMT kB m T (mostProbableSpeed kB m T) →
          v = mostProbableSpeed kB m T) := by
  have ha := mbParameter_pos kB m T hkB hm hT
  have hmode := mostProbableSpeed_eq_modeSpeedA kB m T hkB hm hT
  constructor
  · unfold speedDensityMT
    rw [hmode]
    exact speedDensity_isMaxOn (mbParameter kB m T) ha
  constructor
  · rw [hmode]
    exact modeSpeedA_pos _ ha
  · intro v hv h
    unfold speedDensityMT at h
    rw [hmode] at h ⊢
    exact speedDensity_mode_unique (mbParameter kB m T) ha hv h

/-- The most probable speed is positive. -/
theorem mostProbableSpeed_pos (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    0 < mostProbableSpeed kB m T := by
  rw [mostProbableSpeed_eq_modeSpeedA kB m T hkB hm hT]
  exact modeSpeedA_pos _ (mbParameter_pos kB m T hkB hm hT)

/-! ## Moments -/

/-- **Mean speed (a-parametrisation)**: the first moment of the speed density is
`v̄ = √(4/(π a))`. -/
theorem speedDensity_meanSpeed (a : ℝ) (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), v * speedDensity a v = meanSpeedA a := by
  rw [integral_v_mul_speedDensity a ha, meanSpeedA_eq_two_div a ha]

/-- **Mean speed in the physical variables**: `v̄ = √(8 k_B T / (π m))`. -/
theorem speedDensityMT_meanSpeed (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    ∫ v in Set.Ioi (0 : ℝ), v * speedDensityMT kB m T v = meanSpeed kB m T := by
  have ha := mbParameter_pos kB m T hkB hm hT
  unfold speedDensityMT
  rw [integral_v_mul_speedDensity _ ha, ← meanSpeedA_eq_two_div _ ha,
    ← meanSpeed_eq_meanSpeedA kB m T hkB hm hT]

/-- **Root-mean-square speed (a-parametrisation)**: the square root of the
second moment of the speed density is `v_rms = √(3/(2a))`. -/
theorem speedDensity_rmsSpeed (a : ℝ) (ha : 0 < a) :
    sqrt (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * speedDensity a v) = rmsSpeedA a := by
  rw [integral_vsq_mul_speedDensity a ha]
  rfl

/-- **Root-mean-square speed in the physical variables**: `v_rms = √(3 k_B T / m)`. -/
theorem speedDensityMT_rmsSpeed (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    sqrt (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * speedDensityMT kB m T v) =
      rmsSpeed kB m T := by
  have ha := mbParameter_pos kB m T hkB hm hT
  unfold speedDensityMT
  rw [integral_vsq_mul_speedDensity _ ha, rmsSpeed_eq_rmsSpeedA kB m T hkB hm hT]
  rfl

/-! ## Ordering of the characteristic speeds -/

/-- **Strict ordering (a-parametrisation)**: `v_mp < v̄ < v_rms`. -/
theorem speedOrdering (a : ℝ) (ha : 0 < a) :
    modeSpeedA a < meanSpeedA a ∧ meanSpeedA a < rmsSpeedA a :=
  speedOrderingA a ha

/-- **Strict ordering in the physical variables**: for every `k_B, m, T > 0`,
`v_mp < v̄ < v_rms`. -/
theorem speedOrderingMT (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    mostProbableSpeed kB m T < meanSpeed kB m T ∧ meanSpeed kB m T < rmsSpeed kB m T := by
  have ha := mbParameter_pos kB m T hkB hm hT
  rw [mostProbableSpeed_eq_modeSpeedA kB m T hkB hm hT,
    meanSpeed_eq_meanSpeedA kB m T hkB hm hT, rmsSpeed_eq_rmsSpeedA kB m T hkB hm hT]
  exact speedOrderingA _ ha

/-! ## The `v²` factor and the single Cartesian component -/

/-- **Shell-factor decomposition**: the speed density is `4π v²` times the
radial (three-dimensional) density `(a/π)^{3/2} exp(-a v²)`. -/
theorem speedDensity_shell_factor (a v : ℝ) :
    speedDensity a v = shellFactor v * radialDensity a v :=
  speedDensity_eq_shell_mul_radial a v

/-- **Normalization of the single Cartesian component density**
`g(x) = √(a/π) exp(-a x²)` on the whole line `x ∈ ℝ`. -/
theorem componentDensity_normalization (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, componentDensity a x = 1 :=
  componentDensity_integral_eq_one a ha

/-- The `v²` factor makes the speed density vanish at zero speed, whereas a
single Cartesian component density does not. -/
theorem speedDensity_zero_vs_component (a : ℝ) (ha : 0 < a) :
    speedDensity a 0 = 0 ∧ componentDensity a 0 ≠ 0 := by
  refine ⟨speedDensity_zero a, ?_⟩
  have h := componentDensity_pos a 0 ha
  linarith

/-! ## Non-triviality witnesses -/

/-- The speed density is strictly positive at its mode. -/
theorem speedDensity_pos_at_mode (a : ℝ) (ha : 0 < a) : 0 < speedDensity a (modeSpeedA a) :=
  speedDensity_pos a _ ha (modeSpeedA_pos a ha)

/-- The speed density is not the zero function. -/
theorem speedDensity_ne_zero (a : ℝ) (ha : 0 < a) : ∃ v, speedDensity a v ≠ 0 :=
  ⟨modeSpeedA a, ne_of_gt (speedDensity_pos_at_mode a ha)⟩

/-- Explicit numerical instance at `a = 1` (so `v_mp = 1`, `v̄ = 2/√π`,
`v_rms = √(3/2)`), witnessing that the ordering is not vacuous. -/
theorem speedOrdering_one : modeSpeedA 1 < meanSpeedA 1 ∧ meanSpeedA 1 < rmsSpeedA 1 :=
  speedOrderingA 1 (by norm_num)

end

end ChemLean.MBD

/- ===== verbatim copy: left artifact `Theory.lean` ===== -/
/-
Maxwell–Boltzmann speed distribution and moment ordering — theory entry point.

Theory card TH-000177 (abbreviation MBD).  The entry point collects the whole
statement of the card into a single theorem `maxwellBoltzmannLaw`:

For a classical non-relativistic ideal gas at equilibrium, a molecule of mass
`m > 0` at temperature `T > 0` has a speed `v ≥ 0` distributed with density
`f(v) = 4π [m/(2π k_B T)]^{3/2} v² exp(-m v²/(2 k_B T))`; this density is
normalised, has a unique interior maximum at `v_mp = √(2 k_B T / m)`, its first
and second moments give `v̄ = √(8 k_B T /(π m))` and `v_rms = √(3 k_B T / m)`,
and consequently `v_mp < v̄ < v_rms`.

The scope exclusions of the card (quantum-degenerate gases, relativistic
speeds, non-equilibrium or strongly interacting velocity distributions) are
respected: the formalisation constrains nothing beyond the density above and
the positivity of `k_B, m, T`.
-/

namespace ChemLean.MBD

open Real MeasureTheory

noncomputable section

/-- **The Maxwell–Boltzmann law.**  Normalization, the unique interior maximum,
the first and second moments, and the strict ordering of the three
characteristic speeds, in the physical variables of the theory card. -/
theorem maxwellBoltzmannLaw (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    (∫ v in Set.Ioi (0 : ℝ), speedDensityMT kB m T v = 1) ∧
      IsMaxOn (speedDensityMT kB m T) (Set.Ioi 0) (mostProbableSpeed kB m T) ∧
      (∫ v in Set.Ioi (0 : ℝ), v * speedDensityMT kB m T v = meanSpeed kB m T) ∧
      (sqrt (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * speedDensityMT kB m T v) = rmsSpeed kB m T) ∧
      (mostProbableSpeed kB m T < meanSpeed kB m T ∧ meanSpeed kB m T < rmsSpeed kB m T) :=
  ⟨speedDensityMT_normalization kB m T hkB hm hT,
    (speedDensityMT_unique_mode kB m T hkB hm hT).1,
    speedDensityMT_meanSpeed kB m T hkB hm hT,
    speedDensityMT_rmsSpeed kB m T hkB hm hT,
    speedOrderingMT kB m T hkB hm hT⟩

end

end ChemLean.MBD
