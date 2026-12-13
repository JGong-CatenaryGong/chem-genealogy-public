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
import Definitions
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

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
