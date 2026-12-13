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
import Proofs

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
