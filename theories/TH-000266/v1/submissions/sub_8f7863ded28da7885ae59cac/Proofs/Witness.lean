import Proofs.Main
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp

/-!
# Concrete Non-Vacuity Witness: The One-Dimensional Classical Ideal Gas

We instantiate `FiberedNPT` with a single classical particle (`N = 1`) of mass
`m > 0` in a one-dimensional box `[0, V]` with momentum `u ∈ ℝ`, phase-space
measure `dΓ = dq du / h` (`h > 0`), and internal energy `E_1(q, u) = u² / (2m)`.

We prove:

* `idealGas1D_canonicalZ` — `Z_1(V, β) = (V / h) * √(2πm / β)` for `V, β > 0`,
  obtained by Fubini and the Gaussian integral.
* `idealGas1D_weightIntegral` and `idealGas1D_nptDelta` — exact evaluation of
  `Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)` via Euler's Gamma integral.
* `idealGas1D_dominatedRegularity` — all local domination, integrability, and
  measurability conditions of `DominatedRegularity` hold on `s = (β/2, ∞)`,
  so differentiation under both integral signs is genuinely satisfied.
* `idealGas1D_meanEnthalpy_eq`, `idealGas1D_varEnthalpy_eq`,
  `idealGas1D_varEnthalpy_pos`, `idealGas1D_heatCapacityP_eq`,
  `idealGas1D_heatCapacityP_pos` — exact fluctuation–response values at
  `β = 1/(kB*T)`:
  `⟨𝓗⟩ = (5/2) * kB * T`, `Var(𝓗) = (5/2) * (kB * T)² > 0`, and `C_p = (5/2) * kB > 0`.

本文件以单粒子（`N = 1`）一维经典理想气体实例化 `FiberedNPT`：构型空间为 `[0, V] × ℝ`，
相空间测度为 `dΓ = dq du / h`（`h > 0`），内能为 `E_1(q, u) = u² / (2m)`。
通过 Fubini 与 Gaussian 积分证明 `Z_1(V, β) = (V / h) * √(2πm / β)`，通过 Gamma 积分证明
`Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)`；并在 `s = (β/2, ∞)` 上验证全部局部控制、
可积性与可测性条件，从而真正满足积分号下求导假设。最终得到精确涨落–响应值：
`⟨𝓗⟩ = (5/2) * kB * T`，`Var(𝓗) = (5/2) * (kB * T)² > 0`，`C_p = (5/2) * kB > 0`。
-/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Topology

namespace NPT

/-! ## Elementary integrability on `(0, ∞)` -/

/-- For `a > 0` and any `n : ℕ`, `V ↦ V^n * exp(-(a * V))` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_pow_mul_exp {n : ℕ} {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun V : ℝ => V ^ n * Real.exp (-(a * V))) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => (t / a) ^ n * Real.exp (-t)) (Set.Ioi 0) := by
    have h := (Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)).const_mul
      ((1 / a) ^ n)
    have heq : (fun t : ℝ => (1 / a) ^ n * (Real.exp (-t) * t ^ (((n : ℝ) + 1) - 1))) =
        fun t => (t / a) ^ n * Real.exp (-t) := by
      funext t
      rw [add_sub_cancel_right, Real.rpow_natCast]
      ring
    rwa [heq] at h
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t / a) ^ n * Real.exp (-t)) 0 ha).mpr
    (by simpa using hg)
  have heq : (fun x : ℝ => ((a * x) / a) ^ n * Real.exp (-(a * x))) =
      fun x => x ^ n * Real.exp (-(a * x)) := by
    funext x
    rw [mul_div_cancel_left₀ x (ne_of_gt ha)]
  rwa [heq] at h

/-! ## The one-dimensional classical ideal gas model -/

/-- One-dimensional classical ideal gas (`N = 1`) with particle mass `m` and
    phase-space cell size `h`: configuration space `ℝ × ℝ` (position in `[0, V]`,
    momentum in `ℝ`), normalized phase-space measure `dq du / h`, and kinetic
    internal energy `u² / (2m)`.

    单粒子（`N = 1`）一维经典理想气体：质量 `m`，相空间格元尺度 `h`；
    构型空间 `ℝ × ℝ`（位置在 `[0, V]`，动量在 `ℝ`），归一化相空间测度 `dq du / h`，
    内能为动能 `u² / (2m)`。 -/
abbrev idealGas1D (m h : ℝ) : FiberedNPT where
  Γ := fun _ => ℝ × ℝ
  mspace := fun _ => inferInstance
  phaseMeasure := fun V => ENNReal.ofReal h⁻¹ • ((volume.restrict (Set.Icc 0 V)).prod volume)
  energy := fun _ x => x.2 ^ 2 / (2 * m)

@[simp] theorem idealGas1D_energy (m h V : ℝ) (x : ℝ × ℝ) :
    (idealGas1D m h).energy V x = x.2 ^ 2 / (2 * m) := rfl

@[simp] theorem idealGas1D_phaseMeasure (m h V : ℝ) :
    (idealGas1D m h).phaseMeasure V =
      ENNReal.ofReal h⁻¹ • ((volume.restrict (Set.Icc 0 V)).prod volume) := rfl

@[simp] theorem idealGas1D_microEnthalpy (m h V p : ℝ) (x : ℝ × ℝ) :
    (idealGas1D m h).microEnthalpy p V x = x.2 ^ 2 / (2 * m) + p * V := by
  unfold FiberedNPT.microEnthalpy NPT.microEnthalpy
  rw [idealGas1D_energy]

/-- For `V ≤ 0`, the box `[0, V]` has zero Lebesgue measure, so `phaseMeasure V = 0`. -/
theorem idealGas1D_phaseMeasure_eq_zero_of_nonpos {m h V : ℝ} (hV : V ≤ 0) :
    (idealGas1D m h).phaseMeasure V = 0 := by
  rw [idealGas1D_phaseMeasure]
  have hIcc : volume (Set.Icc 0 V) = 0 := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_eq_zero.mpr (by linarith)
  have hres : volume.restrict (Set.Icc 0 V) = 0 := Measure.restrict_eq_zero.mpr hIcc
  rw [hres, Measure.zero_prod, smul_zero]
/-- Canonical partition function of the 1D ideal gas from Fubini and the
    Gaussian integral: `Z_1(V, β) = (V / h) * √(2πm / β)`.

    由 Fubini 与 Gaussian 积分得到一维理想气体正则配分函数 `Z_1(V, β) = (V / h) * √(2πm / β)`。 -/
theorem idealGas1D_canonicalZ {m h V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (hm : 0 < m)
    (hh : 0 < h) :
    (idealGas1D m h).canonicalZ V β = (V / h) * Real.sqrt (2 * Real.pi * m / β) := by
  unfold FiberedNPT.canonicalZ
  rw [idealGas1D_phaseMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hh).le]
  have hfun : (fun x : ℝ × ℝ => Real.exp (-(β * (x.2 ^ 2 / (2 * m))))) =
      fun x : ℝ × ℝ => (fun _ : ℝ => (1 : ℝ)) x.1 *
        (fun u : ℝ => Real.exp (-(β / (2 * m)) * u ^ 2)) x.2 := by
    funext x
    simp only [one_mul]
    congr 1
    ring
  have hgauss : (∫ u : ℝ, Real.exp (-(β / (2 * m)) * u ^ 2)) =
      Real.sqrt (2 * Real.pi * m / β) := by
    rw [integral_gaussian]
    congr 1
    field_simp
  rw [hfun, integral_prod_mul (μ := volume.restrict (Set.Icc 0 V)) (ν := volume)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => Real.exp (-(β / (2 * m)) * u ^ 2))]
  rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hV.le]
  simp only [smul_eq_mul, mul_one, hgauss]
  ring

/-- Exact unnormalized NPT volume integral of the 1D ideal gas via the Euler
    Gamma integral `∫₀^∞ V e^(-(β p) V) dV = (β p)⁻²`.

    由 Euler Gamma 积分 `∫₀^∞ V e^(-(β p) V) dV = (β p)⁻²` 得到一维理想气体的未归一化体积积分。 -/
theorem idealGas1D_weightIntegral {m h β p : ℝ} (hβ : 0 < β) (hm : 0 < m) (hh : 0 < h)
    (hp : 0 < p) :
    (idealGas1D m h).weightIntegral β p =
      (Real.sqrt (2 * Real.pi * m) / h) * (β ^ (-(5 : ℝ) / 2) / p ^ 2) := by
  unfold FiberedNPT.weightIntegral
  have hcongr : (∫ V in Set.Ioi 0,
      (idealGas1D m h).canonicalZ V β * Real.exp (-(β * p * V))) =
      ∫ V in Set.Ioi 0,
        (Real.sqrt (2 * Real.pi * m / β) / h) * (V ^ ((2 : ℝ) - 1) * Real.exp (-((β * p) * V))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro V hV
    dsimp only
    rw [idealGas1D_canonicalZ hV hβ hm hh]
    have h1 : V ^ ((2 : ℝ) - 1) = V := by norm_num
    rw [h1]
    ring
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2)
    (mul_pos hβ hp)]
  have hG : Real.Gamma 2 = 1 := by
    simp
  rw [hG, mul_one]
  have hsq : Real.sqrt (2 * Real.pi * m / β) = Real.sqrt (2 * Real.pi * m) * β ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hβ.le]
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ.le, one_div, div_eq_mul_inv]
  rw [hsq]
  have hrpow : β ^ (-(1 : ℝ) / 2) * ((1 / (β * p)) ^ (2 : ℝ)) = β ^ (-(5 : ℝ) / 2) / p ^ 2 := by
    have hinv : ((1 / (β * p)) ^ (2 : ℝ)) = (β * p) ^ (-(2 : ℝ)) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    rw [hinv, Real.mul_rpow hβ.le hp.le, ← mul_assoc, ← Real.rpow_add hβ]
    rw [show (-(1 : ℝ) / 2) + -(2 : ℝ) = -(5 : ℝ) / 2 by ring]
    rw [Real.rpow_neg hp.le]
    conv_rhs => rw [div_eq_mul_inv]
    rw [Real.rpow_two]
  calc
    Real.sqrt (2 * Real.pi * m) * β ^ (-(1 : ℝ) / 2) / h * (1 / (β * p)) ^ (2 : ℝ)
        = (Real.sqrt (2 * Real.pi * m) / h) * (β ^ (-(1 : ℝ) / 2) * (1 / (β * p)) ^ (2 : ℝ)) := by
      ring
    _ = (Real.sqrt (2 * Real.pi * m) / h) * (β ^ (-(5 : ℝ) / 2) / p ^ 2) := by rw [hrpow]

/-- Exact NPT partition function of the 1D ideal gas:
    `Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)`.

    一维理想气体的精确 NPT 配分函数：`Δ_1(β, p) = √(2πm) / (h * V₀ * p²) * β^(-5/2)`。 -/
theorem idealGas1D_nptDelta {m h V₀ β p : ℝ} (hV₀ : 0 < V₀) (hβ : 0 < β) (hm : 0 < m)
    (hh : 0 < h) (hp : 0 < p) :
    (idealGas1D m h).nptDelta V₀ β p =
      (Real.sqrt (2 * Real.pi * m) / (h * V₀ * p ^ 2)) * β ^ (-(5 : ℝ) / 2) := by
  unfold FiberedNPT.nptDelta
  rw [idealGas1D_weightIntegral hβ hm hh hp]
  field_simp

/-- Prefactor `√(2πm) / (h * V₀ * p²)` is positive. -/
theorem idealGas1D_prefactor_pos {m h V₀ p : ℝ} (hV₀ : 0 < V₀) (hm : 0 < m) (hh : 0 < h)
    (hp : 0 < p) :
    0 < Real.sqrt (2 * Real.pi * m) / (h * V₀ * p ^ 2) := by
  have hs : 0 < Real.sqrt (2 * Real.pi * m) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- First derivative of `ln Δ_1` at any `β > 0`: `∂β ln Δ_1 = -(5 / (2β))`. -/
theorem idealGas1D_hasDerivAt_logDelta {m h V₀ β p : ℝ} (hV₀ : 0 < V₀) (hβ : 0 < β)
    (hm : 0 < m) (hh : 0 < h) (hp : 0 < p) :
    HasDerivAt (fun b => (idealGas1D m h).logDelta V₀ p b) (-(5 / (2 * β))) β := by
  let C : ℝ := Real.sqrt (2 * Real.pi * m) / (h * V₀ * p ^ 2)
  have hC : C ≠ 0 := ne_of_gt (idealGas1D_prefactor_pos hV₀ hm hh hp)
  have heq : (fun b => (idealGas1D m h).logDelta V₀ p b) =ᶠ[𝓝 β]
      fun b => Real.log C - (5 / 2 : ℝ) * Real.log b := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    unfold FiberedNPT.logDelta
    rw [idealGas1D_nptDelta hV₀ hb hm hh hp, Real.log_mul hC (Real.rpow_pos_of_pos hb _).ne',
      Real.log_rpow hb]
    ring
  have hlog : HasDerivAt (fun b => Real.log b) β⁻¹ β := Real.hasDerivAt_log (ne_of_gt hβ)
  have hbase := (hasDerivAt_const β (Real.log C)).sub (hlog.const_mul (5 / 2 : ℝ))
  have hval : (0 : ℝ) - 5 / 2 * β⁻¹ = -(5 / (2 * β)) := by
    field_simp
    ring
  rw [hval] at hbase
  exact hbase.congr_of_eventuallyEq heq

/-- Second derivative of `ln Δ_1` at any `β > 0`: `∂²β ln Δ_1 = 5 / (2β²)`. -/
theorem idealGas1D_hasDerivAt_deriv_logDelta {m h V₀ β p : ℝ} (hV₀ : 0 < V₀) (hβ : 0 < β)
    (hm : 0 < m) (hh : 0 < h) (hp : 0 < p) :
    HasDerivAt (deriv (fun b => (idealGas1D m h).logDelta V₀ p b)) (5 / (2 * β ^ 2)) β := by
  have heq : deriv (fun b => (idealGas1D m h).logDelta V₀ p b) =ᶠ[𝓝 β]
      fun b => -(5 / (2 * b)) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact (idealGas1D_hasDerivAt_logDelta hV₀ hb hm hh hp).deriv
  have hden : HasDerivAt (fun b => 2 * b) 2 β := by
    simpa using (hasDerivAt_id β).const_mul 2
  have hdiv := (hasDerivAt_const β (5 : ℝ)).div hden (by positivity : (2 : ℝ) * β ≠ 0)
  have hneg := hdiv.neg
  have hval : -((0 * (2 * β) - 5 * 2) / (2 * β) ^ 2) = 5 / (2 * β ^ 2) := by
    field_simp
    ring
  rw [hval] at hneg
  exact hneg.congr_of_eventuallyEq heq

/-! ## Gaussian moment integrability and domination constants -/

/-- Gaussian integrability of `u^s * exp(-(a * u²))` for natural `s` and `a > 0`. -/
theorem integrable_gauss_nat_pow {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Integrable (fun u : ℝ => u ^ s * Real.exp (-(a * u ^ 2))) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := a) (s := (s : ℝ)) ha
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg s))
  simpa only [Real.rpow_natCast, neg_mul] using h

/-- Gaussian integrability of `(u² / (2a)) * exp(-(a * u²))` for `a > 0`. -/
theorem integrable_gauss_sq_div {a c : ℝ} (ha : 0 < a) (_hc : c ≠ 0) :
    Integrable (fun u : ℝ => (u ^ 2 / c) * Real.exp (-(a * u ^ 2))) volume := by
  have h := (integrable_gauss_nat_pow ha 2).div_const c
  apply h.congr
  filter_upwards with u
  ring

/-- Gaussian integrability in the form `exp(-(c * u²))` (matching `neg_mul`). -/
theorem integrable_exp_neg_mul_sq' {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
  have h := integrable_exp_neg_mul_sq (b := c) hc
  simpa only [neg_mul] using h

/-- Integrability of `exp(-(b * (u² / (2m))))` for `b, m > 0`. -/
theorem integrable_ig_exp {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun u : ℝ => Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
  have h := integrable_exp_neg_mul_sq' (c := b / (2 * m)) (by positivity)
  apply h.congr
  filter_upwards with u
  congr 1
  ring

/-- Integrability of `(u² / (2m)) * exp(-(b * (u² / (2m))))` for `b, m > 0`. -/
theorem integrable_ig_energy_exp {b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
  have h := (integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2).div_const (2 * m)
  apply h.congr
  filter_upwards with u
  ring

/-- Exponent normalization `-(b * (u² / (2m))) = -((b / (2m)) * u²)` under `Real.exp`. -/
theorem ig_exp_eq (b m u : ℝ) :
    Real.exp (-(b * (u ^ 2 / (2 * m)))) = Real.exp (-((b / (2 * m)) * u ^ 2)) := by
  congr 1
  ring

/-- `K₀ = ∫ exp(-((β/2)/(2m)) u²) du` (finite Gaussian normalizer). -/
def igK0 (m β : ℝ) : ℝ :=
  ∫ u : ℝ, Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))

/-- `K₁ = ∫ (u²/(2m)) * exp(-((β/2)/(2m)) u²) du` (finite kinetic first moment). -/
def igK1 (m β : ℝ) : ℝ :=
  ∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))

/-- `K₂ = ∫ 2 * (u²/(2m))² * exp(-((β/2)/(2m)) u²) du` (finite kinetic second-moment bound). -/
def igK2 (m β : ℝ) : ℝ :=
  ∫ u : ℝ, 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))

theorem igK0_nonneg {m β : ℝ} : 0 ≤ igK0 m β := by
  apply integral_nonneg
  intro u
  exact (Real.exp_pos _).le

theorem igK1_nonneg (hm : 0 < m) {β : ℝ} : 0 ≤ igK1 m β := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * m)) (Real.exp_pos _).le

theorem igK2_nonneg (_hm : 0 < m) {β : ℝ} : 0 ≤ igK2 m β := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _)) (Real.exp_pos _).le

theorem igK0_integrable (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun u : ℝ => Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))) volume := by
  have h := integrable_exp_neg_mul_sq' (c := (β / 2) / (2 * m)) (by positivity)
  apply h.congr
  filter_upwards with u
  congr 1
  ring

theorem igK1_integrable (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
      volume := by
  have h := integrable_gauss_sq_div (a := (β / 2) / (2 * m)) (c := 2 * m) (by positivity) (by positivity)
  apply h.congr
  filter_upwards with u
  congr 2
  ring

theorem igK2_integrable (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun u : ℝ => 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
      volume := by
  have h := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 4
  have h2 : (fun u : ℝ => 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))) =
      fun u => (1 / (2 * m ^ 2)) * (u ^ 4 * Real.exp (-(((β / 2) / (2 * m)) * u ^ 2))) := by
    funext u
    have hexp : Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) =
        Real.exp (-(((β / 2) / (2 * m)) * u ^ 2)) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [h2]
  exact h.const_mul _

/-- Integral over `phaseMeasure V` of a function depending only on momentum. -/
theorem idealGas1D_integral_comp_snd {m h V : ℝ} (hV : 0 ≤ V) (hh : 0 < h)
    (g : ℝ → ℝ) (hg : Integrable g volume) :
    (∫ x : ℝ × ℝ, g x.2 ∂((idealGas1D m h).phaseMeasure V)) = (V / h) * ∫ u, g u := by
  rw [idealGas1D_phaseMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hh).le]
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 V)) := ⟨by simp [Real.volume_Icc]⟩
  rw [integral_prod (fun x : ℝ × ℝ => g x.2) (hg.comp_snd (volume.restrict (Set.Icc 0 V)))]
  simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hV]
  simp only [smul_eq_mul]
  ring

/-- Integrability over `phaseMeasure V` of a function depending only on an
    integrable momentum profile. -/
theorem idealGas1D_integrable_comp_snd {m h V : ℝ} (hh : 0 < h) (g : ℝ → ℝ)
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ × ℝ => g x.2) ((idealGas1D m h).phaseMeasure V) := by
  rw [idealGas1D_phaseMeasure]
  apply (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hh))
    ENNReal.ofReal_ne_top).mpr
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 V)) := ⟨by simp [Real.volume_Icc]⟩
  exact hg.comp_snd (volume.restrict (Set.Icc 0 V))

/-- Explicit first moment on each fiber: `innerM1 V b p = (V/h) * (L₁(b) + p V L₀(b))`. -/
theorem idealGas1D_innerM1_eq {m h V p b : ℝ} (hV : 0 ≤ V) (hh : 0 < h) (hb : 0 < b)
    (hm : 0 < m) :
    (idealGas1D m h).innerM1 V b p =
      (V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        p * V * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m)))))) := by
  unfold FiberedNPT.innerM1
  have hg1 : Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_energy_exp hb hm
  have hg0 : Integrable (fun u : ℝ => Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_exp hb hm
  have hsum := hg1.add (hg0.const_mul (p * V))
  have hg : Integrable (fun u : ℝ => (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      volume := by
    apply hsum.congr
    filter_upwards with u
    simp only [Pi.add_apply]
    ring
  have hfun : (fun x : ℝ × ℝ => (idealGas1D m h).microEnthalpy p V x *
      Real.exp (-(b * (idealGas1D m h).energy V x))) =
      fun x => (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) := by
    funext x
    simp only [idealGas1D_microEnthalpy]
  have hint : (∫ u : ℝ, (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))) =
      (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        p * V * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))) := by
    rw [← integral_const_mul, ← integral_add hg1 (hg0.const_mul (p * V))]
    apply integral_congr_ae
    exact ae_of_all _ (fun u => by ring)
  rw [hfun, idealGas1D_integral_comp_snd hV hh _ hg, hint]

/-- Explicit second moment on each fiber:
    `innerM2 V b p = (V/h) * (L₂(b) + 2 p V L₁(b) + (p V)² L₀(b))`. -/
theorem idealGas1D_innerM2_eq {m h V p b : ℝ} (hV : 0 ≤ V) (hh : 0 < h) (hb : 0 < b)
    (hm : 0 < m) :
    (idealGas1D m h).innerM2 V b p =
      (V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m)))))) := by
  unfold FiberedNPT.innerM2
  have hg2 : Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      volume := by
    have h := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have heq : (fun u : ℝ => (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) =
        fun u => (1 / (4 * m ^ 2)) * (u ^ 4 * Real.exp (-((b / (2 * m)) * u ^ 2))) := by
      funext u
      rw [ig_exp_eq]
      ring
    rw [heq]
    exact h.const_mul _
  have hg1 : Integrable (fun u : ℝ => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_energy_exp hb hm
  have hg0 : Integrable (fun u : ℝ => Real.exp (-(b * (u ^ 2 / (2 * m))))) volume :=
    integrable_ig_exp hb hm
  have hsum := (hg2.add (hg1.const_mul (2 * (p * V)))).add (hg0.const_mul ((p * V) ^ 2))
  have hg : Integrable (fun u : ℝ => (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      volume := by
    apply hsum.congr
    filter_upwards with u
    simp only [Pi.add_apply]
    ring
  have hfun : (fun x : ℝ × ℝ => ((idealGas1D m h).microEnthalpy p V x) ^ 2 *
      Real.exp (-(b * (idealGas1D m h).energy V x))) =
      fun x => (x.2 ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) := by
    funext x
    simp only [idealGas1D_microEnthalpy]
  have hint : (∫ u : ℝ, (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) =
      (∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))) := by
    calc (∫ u : ℝ, (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))))
        = ∫ u : ℝ, (((u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
            2 * (p * V) * ((u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m)))))) +
            (p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))) := by
          apply integral_congr_ae
          exact ae_of_all _ (fun u => by ring)
      _ = ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
            ∫ u : ℝ, 2 * (p * V) * ((u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m)))))) +
            (∫ u : ℝ, (p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) := by
          exact (integral_add (hg2.add (hg1.const_mul (2 * (p * V)))) (hg0.const_mul ((p * V) ^ 2))).trans
            (by rw [integral_add' hg2 (hg1.const_mul (2 * (p * V)))])
      _ = _ := by
          rw [integral_const_mul, integral_const_mul]
  rw [hfun, idealGas1D_integral_comp_snd hV hh _ hg, hint]

/-! ## Domination bounds for the 1D ideal gas on `(β/2, ∞)` -/

/-- Inner dominator for `Z_1(V, b)` on `(β/2, ∞)`. -/
def igBoundZ (m β : ℝ) (x : ℝ × ℝ) : ℝ :=
  |x.2 ^ 2 / (2 * m)| * Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m))))

/-- Outer dominator for `weightIntegral` of the 1D ideal gas. -/
def igBoundW (m h β p V : ℝ) : ℝ :=
  (V / h) * (igK1 m β + p * V * igK0 m β) * Real.exp (-(((β / 2) * p) * V))

/-- Outer dominator for `firstMomentIntegral` of the 1D ideal gas. -/
def igBoundM1 (m h β p V : ℝ) : ℝ :=
  (V / h) * (igK2 m β + 2 * (p * V) ^ 2 * igK0 m β) * Real.exp (-(((β / 2) * p) * V))

theorem igBoundZ_integrable {m h β V : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β) :
    Integrable (igBoundZ m β) ((idealGas1D m h).phaseMeasure V) := by
  have heq : igBoundZ m β = fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
    funext x
    unfold igBoundZ
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
  rw [heq]
  exact idealGas1D_integrable_comp_snd hh _ (igK1_integrable hm hβ)

theorem igBoundW_integrable {m h β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    IntegrableOn (igBoundW m h β p) (Set.Ioi 0) := by
  have ha : 0 < (β / 2) * p := by positivity
  have h1 := (integrableOn_Ioi_pow_mul_exp (n := 1) ha).const_mul (igK1 m β / h)
  have h2 := (integrableOn_Ioi_pow_mul_exp (n := 2) ha).const_mul (p * igK0 m β / h)
  have hsum := h1.add h2
  have heq : (fun V => (igK1 m β / h) * (V ^ 1 * Real.exp (-(((β / 2) * p) * V))) +
      (p * igK0 m β / h) * (V ^ 2 * Real.exp (-(((β / 2) * p) * V)))) = igBoundW m h β p := by
    funext V
    unfold igBoundW
    ring
  apply hsum.congr
  filter_upwards with V
  exact congrFun heq V

theorem igBoundM1_integrable {m h β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    IntegrableOn (igBoundM1 m h β p) (Set.Ioi 0) := by
  have ha : 0 < (β / 2) * p := by positivity
  have h1 := (integrableOn_Ioi_pow_mul_exp (n := 1) ha).const_mul (igK2 m β / h)
  have h3 := (integrableOn_Ioi_pow_mul_exp (n := 3) ha).const_mul (2 * p ^ 2 * igK0 m β / h)
  have hsum := h1.add h3
  have heq : (fun V => (igK2 m β / h) * (V ^ 1 * Real.exp (-(((β / 2) * p) * V))) +
      (2 * p ^ 2 * igK0 m β / h) * (V ^ 3 * Real.exp (-(((β / 2) * p) * V)))) = igBoundM1 m h β p := by
    funext V
    unfold igBoundM1
    ring
  apply hsum.congr
  filter_upwards with V
  exact congrFun heq V

/-- Pointwise bound for the first-moment volume integrand of the 1D ideal gas. -/
theorem ig_innerM1_bound {m h β V p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hp : 0 < p) (hV : 0 < V) (hb : β / 2 < b) :
    ‖-((idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V)))‖ ≤ igBoundW m h β p V := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  let g₁ : ℝ → ℝ := fun u => (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))
  let g₂ : ℝ → ℝ := fun u => (u ^ 2 / (2 * m)) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) +
    (p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))
  have hg₁ : Integrable g₁ volume := by
    have hE := integrable_ig_energy_exp hb' hm
    have h0 := integrable_ig_exp hb' hm
    have hsum := hE.add (h0.const_mul (p * V))
    apply hsum.congr
    filter_upwards with u
    dsimp [g₁]
    ring
  have hg₂ : Integrable g₂ volume :=
    (igK1_integrable hm hβ).add ((igK0_integrable hm hβ).const_mul (p * V))
  have hexp_le : ∀ u : ℝ,
      Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) := by
    intro u
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_of_lt hb) (div_nonneg (sq_nonneg _) (by positivity))))
  have hle : g₁ ≤ g₂ := by
    intro u
    have hA : 0 ≤ u ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hB : 0 ≤ p * V := (mul_pos hp hV).le
    have he := hexp_le u
    have hstep : (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤
        (u ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) :=
      mul_le_mul_of_nonneg_left he (add_nonneg hA hB)
    dsimp [g₁, g₂]
    nlinarith [hstep]
  have hEq : (idealGas1D m h).innerM1 V b p = (V / h) * ∫ u, g₁ u := by
    unfold FiberedNPT.innerM1
    exact idealGas1D_integral_comp_snd hV.le hh g₁ hg₁
  have hle_int : (∫ u, g₁ u) ≤ igK1 m β + p * V * igK0 m β := by
    calc (∫ u, g₁ u) ≤ ∫ u, g₂ u := integral_mono hg₁ hg₂ hle
      _ = igK1 m β + p * V * igK0 m β := by
        rw [integral_add (igK1_integrable hm hβ) ((igK0_integrable hm hβ).const_mul (p * V)),
          integral_const_mul]
        rfl
  have hnonneg : 0 ≤ (idealGas1D m h).innerM1 V b p := by
    rw [hEq]
    apply mul_nonneg (div_nonneg hV.le hh.le)
    apply integral_nonneg
    intro u
    exact mul_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (mul_pos hp hV).le)
      (Real.exp_pos _).le
  have hub : (idealGas1D m h).innerM1 V b p ≤ (V / h) * (igK1 m β + p * V * igK0 m β) := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hle_int (div_nonneg hV.le hh.le)
  have hvol : Real.exp (-(b * p * V)) ≤ Real.exp (-(((β / 2) * p) * V)) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hb) hp.le) hV.le))
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hnonneg, abs_of_pos (Real.exp_pos _)]
  unfold igBoundW
  exact mul_le_mul hub hvol (Real.exp_pos _).le
    (mul_nonneg (div_nonneg hV.le hh.le)
      (add_nonneg (igK1_nonneg hm) (mul_nonneg (mul_pos hp hV).le igK0_nonneg)))

/-- Pointwise bound for the second-moment volume integrand of the 1D ideal gas. -/
theorem ig_innerM2_bound {m h β V p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hp : 0 < p) (hV : 0 < V) (hb : β / 2 < b) :
    ‖-((idealGas1D m h).innerM2 V b p * Real.exp (-(b * p * V)))‖ ≤ igBoundM1 m h β p V := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  let g₁ : ℝ → ℝ := fun u => (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))
  let g₂ : ℝ → ℝ := fun u => 2 * (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) +
    2 * (p * V) ^ 2 * Real.exp (-((β / 2) * (u ^ 2 / (2 * m))))
  have hg₁ : Integrable g₁ volume := by
    have h4 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2
    have h0 := integrable_exp_neg_mul_sq' (c := b / (2 * m)) (by positivity)
    have hsum := ((h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / m))).add
      (h0.const_mul ((p * V) ^ 2))
    apply hsum.congr
    filter_upwards with u
    dsimp [g₁]
    ring
  have hg₂ : Integrable g₂ volume := (igK2_integrable hm hβ).add
    ((igK0_integrable hm hβ).const_mul (2 * (p * V) ^ 2))
  have hexp_le : ∀ u : ℝ,
      Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) := by
    intro u
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_of_lt hb) (div_nonneg (sq_nonneg _) (by positivity))))
  have hle : g₁ ≤ g₂ := by
    intro u
    have hA : 0 ≤ u ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hB : 0 ≤ p * V := (mul_pos hp hV).le
    have he := hexp_le u
    have hsq_le : (u ^ 2 / (2 * m) + p * V) ^ 2 ≤ 2 * (u ^ 2 / (2 * m)) ^ 2 + 2 * (p * V) ^ 2 := by
      nlinarith [sq_nonneg (u ^ 2 / (2 * m) - p * V)]
    have hstep2 : (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m)))) ≤
        (2 * (u ^ 2 / (2 * m)) ^ 2 + 2 * (p * V) ^ 2) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))) :=
      mul_le_mul hsq_le he (Real.exp_pos _).le (by positivity)
    dsimp [g₁, g₂]
    nlinarith [hstep2]
  have hEq : (idealGas1D m h).innerM2 V b p = (V / h) * ∫ u, g₁ u := by
    unfold FiberedNPT.innerM2
    exact idealGas1D_integral_comp_snd hV.le hh g₁ hg₁
  have hle_int : (∫ u, g₁ u) ≤ igK2 m β + 2 * (p * V) ^ 2 * igK0 m β := by
    calc (∫ u, g₁ u) ≤ ∫ u, g₂ u := integral_mono hg₁ hg₂ hle
      _ = igK2 m β + 2 * (p * V) ^ 2 * igK0 m β := by
        rw [integral_add (igK2_integrable hm hβ) ((igK0_integrable hm hβ).const_mul (2 * (p * V) ^ 2)),
          integral_const_mul]
        rfl
  have hnonneg : 0 ≤ (idealGas1D m h).innerM2 V b p := by
    rw [hEq]
    apply mul_nonneg (div_nonneg hV.le hh.le)
    apply integral_nonneg
    intro u
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hub : (idealGas1D m h).innerM2 V b p ≤ (V / h) * (igK2 m β + 2 * (p * V) ^ 2 * igK0 m β) := by
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hle_int (div_nonneg hV.le hh.le)
  have hvol : Real.exp (-(b * p * V)) ≤ Real.exp (-(((β / 2) * p) * V)) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hb) hp.le) hV.le))
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hnonneg, abs_of_pos (Real.exp_pos _)]
  unfold igBoundM1
  exact mul_le_mul hub hvol (Real.exp_pos _).le
    (mul_nonneg (div_nonneg hV.le hh.le)
      (add_nonneg (igK2_nonneg hm) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) igK0_nonneg)))

/-- Measurability of the outer `weightIntegral` integrand on `Ioi 0` for `b > 0`. -/
theorem ig_outerW_meas {m h p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hb : 0 < b) :
    AEStronglyMeasurable (fun V => (idealGas1D m h).canonicalZ V b * Real.exp (-(b * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
  have hcont : Continuous (fun V : ℝ => (V / h) * Real.sqrt (2 * Real.pi * m / b) *
      Real.exp (-(b * p * V))) := by fun_prop
  apply (hcont.aestronglyMeasurable.restrict).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
  rw [idealGas1D_canonicalZ hV hb hm hh]

/-- Integrability of the outer `weightIntegral` integrand on `Ioi 0` for `b, p > 0`. -/
theorem ig_outerW_int {m h p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hb : 0 < b) (hp : 0 < p) :
    IntegrableOn (fun V => (idealGas1D m h).canonicalZ V b * Real.exp (-(b * p * V)))
      (Set.Ioi 0) := by
  have h1 := (integrableOn_Ioi_pow_mul_exp (n := 1) (mul_pos hb hp)).const_mul
    (Real.sqrt (2 * Real.pi * m / b) / h)
  exact IntegrableOn.congr_fun h1 (fun V hV => by
    rw [idealGas1D_canonicalZ hV hb hm hh]
    ring) measurableSet_Ioi

/-- Inner `Z_1(V, b)` is differentiable at `b` for every `V`. -/
theorem ig_hasDerivAt_canonicalZ {m h V b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hb : β / 2 < b) :
    HasDerivAt (fun b' => (idealGas1D m h).canonicalZ V b')
      (-∫ x, (idealGas1D m h).energy V x * Real.exp (-(b * (idealGas1D m h).energy V x))
        ∂((idealGas1D m h).phaseMeasure V)) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs_b : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  apply (idealGas1D m h).hasDerivAt_canonicalZ_of_dominated V b 0 hs_b
    (boundZ := igBoundZ m β)
  · exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb' hm)
  · filter_upwards [hs_b] with b' hb''
    have hcont : Continuous (fun x : ℝ × ℝ => Real.exp (-(b' * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · have hcont : Continuous (fun x : ℝ × ℝ => (x.2 ^ 2 / (2 * m)) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by
      fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · apply ae_of_all
    intro x b' hb''
    have hE : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hexp : Real.exp (-(b' * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt (Set.mem_Ioi.mp hb'')) hE
      nlinarith [hmul]
    unfold igBoundZ
    rw [abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left hexp hE
  · exact igBoundZ_integrable hm hh hβ

/-- Outer `weightIntegral` of the 1D ideal gas is differentiable on `(β/2, ∞)`,
    and its derivative integrand `M₁` is integrable on `Ioi 0`. -/
theorem idealGas1D_hasDerivAt_weightIntegral {m h β p b : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 < β) (hp : 0 < p) (hb : β / 2 < b) :
    IntegrableOn (fun V => (idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b' => (idealGas1D m h).weightIntegral b' p)
        (-(idealGas1D m h).firstMomentIntegral b p) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  have hMeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun V => (idealGas1D m h).canonicalZ V b' * Real.exp (-(b' * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs] with b' hb''
    exact ig_outerW_meas hm hh (lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb''))
  have hInnerInt0 : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => Real.exp (-(b' * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb'' hm)
  have hInnerIntE : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => (idealGas1D m h).energy V x * Real.exp (-(b' * (idealGas1D m h).energy V x)))
      ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    exact idealGas1D_integrable_comp_snd hh
      (fun u => (u ^ 2 / (2 * m)) * Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb'' hm)
  have hDerivMeas : AEStronglyMeasurable
      (fun V => (idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous (fun V : ℝ =>
      ((V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        p * V * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))))) * Real.exp (-(b * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM1_eq hV.le hh hb' hm]
  exact (idealGas1D m h).hasDerivAt_weightIntegral_of_dominated b p hs hMeas
    (ig_outerW_int hm hh hb' hp) (fun V b' hb'' => ig_hasDerivAt_canonicalZ hm hh hβ hb'')
    hInnerInt0 hInnerIntE hDerivMeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
      intro b' hb''
      exact ig_innerM1_bound hm hh hβ hp hV hb'')
    (igBoundW_integrable hβ hp)

/-- Inner `innerM1` of the 1D ideal gas is differentiable at `b` for every `V`. -/
theorem ig_hasDerivAt_innerM1 {m h V p b : ℝ} (hm : 0 < m) (hh : 0 < h) (hβ : 0 < β)
    (hp : 0 < p) (hb : β / 2 < b) :
    HasDerivAt (fun b' => (idealGas1D m h).innerM1 V b' p)
      (-∫ x, (idealGas1D m h).energy V x * (idealGas1D m h).microEnthalpy p V x *
        Real.exp (-(b * (idealGas1D m h).energy V x)) ∂((idealGas1D m h).phaseMeasure V)) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs_b : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  have hIntM1 : Integrable (fun x : ℝ × ℝ => (idealGas1D m h).microEnthalpy p V x *
      Real.exp (-(b * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    have hE := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => u ^ 2 / (2 * m) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb' hm)
    have h0 := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => (p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      ((integrable_ig_exp hb' hm).const_mul (p * V))
    have hsum := hE.add h0
    apply hsum.congr
    filter_upwards with x
    simp only [Pi.add_apply, idealGas1D_microEnthalpy]
    ring
  have hIntHE : Integrable (fun x : ℝ × ℝ => (idealGas1D m h).energy V x *
      (idealGas1D m h).microEnthalpy p V x * Real.exp (-(b * (idealGas1D m h).energy V x)))
      ((idealGas1D m h).phaseMeasure V) := by
    have h4 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy])
  apply (idealGas1D m h).hasDerivAt_innerM1_of_dominated V b p hs_b hIntM1
    (boundM1 := fun x => (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) *
      Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))))
  · filter_upwards [hs_b] with b' hb''
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b' * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by
      fun_prop
    exact (hcont.aestronglyMeasurable.smul_measure _)
  · by_cases hV : 0 < V
    · apply ae_of_all
      intro x b' hb''
      have hb'' : β / 2 < b' := Set.mem_Ioi.mp hb''
      have hA : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
      have hB : 0 ≤ p * V := (mul_pos hp hV).le
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb'') hA
      have hexp : Real.exp (-(b' * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
        apply Real.exp_le_exp.mpr
        linarith
      simp only [idealGas1D_microEnthalpy, abs_of_nonneg (mul_nonneg (add_nonneg hA hB) hA)]
      nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg (add_nonneg hA hB) hA)]
    · rw [idealGas1D_phaseMeasure_eq_zero_of_nonpos (le_of_not_gt hV)]
      simp
  · have h4 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
        volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact idealGas1D_integrable_comp_snd hh _ hg

/-- Outer `firstMomentIntegral` of the 1D ideal gas is differentiable on `(β/2, ∞)`,
    and its derivative integrand `M₂` is integrable on `Ioi 0`. -/
theorem idealGas1D_hasDerivAt_firstMomentIntegral {m h β p b : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hβ : 0 < β) (hp : 0 < p) (hb : β / 2 < b) :
    IntegrableOn (fun V => (idealGas1D m h).innerM2 V b p * Real.exp (-(b * p * V))) (Set.Ioi 0) ∧
      HasDerivAt (fun b' => (idealGas1D m h).firstMomentIntegral b' p)
        (-(idealGas1D m h).secondMomentIntegral b p) b := by
  have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
  have hs : Set.Ioi (β / 2) ∈ 𝓝 b := Ioi_mem_nhds hb
  have hMeas : ∀ᶠ b' in 𝓝 b, AEStronglyMeasurable
      (fun V => (idealGas1D m h).innerM1 V b' p * Real.exp (-(b' * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hs] with b' hb''
    have hb'' : 0 < b' := (lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb''))
    have hcont : Continuous (fun V : ℝ =>
      (V / h) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b' * (u ^ 2 / (2 * m))))) * Real.exp (-(b' * p * V)) +
        (V / h) * (p * V) * (∫ u : ℝ, Real.exp (-(b' * (u ^ 2 / (2 * m))))) * Real.exp (-(b' * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM1_eq hV.le hh hb'' hm]
    ring
  have hIntM1 : IntegrableOn (fun V => (idealGas1D m h).innerM1 V b p * Real.exp (-(b * p * V)))
      (Set.Ioi 0) := (idealGas1D_hasDerivAt_weightIntegral hm hh hβ hp (Set.mem_Ioi.mp hb)).1
  have hInnerInt0 : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => Real.exp (-(b' * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb'' hm)
  have hInnerIntM1 : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => (idealGas1D m h).microEnthalpy p V x * Real.exp (-(b' * (idealGas1D m h).energy V x)))
      ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb'')
    have hE := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => u ^ 2 / (2 * m) * Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb'' hm)
    have h0 := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => (p * V) * Real.exp (-(b' * (u ^ 2 / (2 * m)))))
      ((integrable_ig_exp hb'' hm).const_mul (p * V))
    have hsum := hE.add h0
    apply hsum.congr
    filter_upwards with x
    simp only [Pi.add_apply, idealGas1D_microEnthalpy]
    ring
  have hInnerIntHE : ∀ V, ∀ b' ∈ Set.Ioi (β / 2), Integrable
      (fun x => (idealGas1D m h).energy V x * (idealGas1D m h).microEnthalpy p V x *
        Real.exp (-(b' * (idealGas1D m h).energy V x))) ((idealGas1D m h).phaseMeasure V) := by
    intro V b' hb''
    have hb'' : 0 < b' := (lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb''))
    have h4 := integrable_gauss_nat_pow (a := b' / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b' / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-((b' / (2 * m)) * u ^ 2))) volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply]
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy]
      ring)
  have hDerivMeas : AEStronglyMeasurable
      (fun V => (idealGas1D m h).innerM2 V b p * Real.exp (-(b * p * V)))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous (fun V : ℝ =>
      ((V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))))) * Real.exp (-(b * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM2_eq hV.le hh hb' hm]
  exact (idealGas1D m h).hasDerivAt_firstMomentIntegral_of_dominated b p hs hMeas hIntM1
    (fun V b' hb'' => ig_hasDerivAt_innerM1 hm hh hβ hp hb'') hInnerInt0 hInnerIntM1 hInnerIntHE
    hDerivMeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
      intro b' hb''
      exact ig_innerM2_bound hm hh hβ hp hV hb'')
    (igBoundM1_integrable hβ hp)

/-- **The 1D classical ideal gas satisfies `DominatedRegularity` on `(β/2, ∞)`.**

    All convergence, finite-moment, measurability, and local domination
    conditions required for differentiation under the `dΓ` and `dV` integral
    signs are verified constructively.

    **一维经典理想气体在 `(β/2, ∞)` 上满足 `DominatedRegularity`。** 构造性地验证了
    `dΓ` 与 `dV` 积分号下求导所需的全部收敛性、矩有限性、可测性与局部控制条件。 -/
def idealGas1D_dominatedRegularity {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    (idealGas1D m h).DominatedRegularity V₀ β p (Set.Ioi (β / 2)) where
  V₀_pos := hV₀
  mem_nhds := Ioi_mem_nhds (by linarith)
  isOpen := isOpen_Ioi
  delta_pos := by
    intro b hb
    have hb : β / 2 < b := Set.mem_Ioi.mp hb
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    rw [idealGas1D_nptDelta hV₀ hb' hm hh hp]
    exact mul_pos (idealGas1D_prefactor_pos hV₀ hm hh hp) (Real.rpow_pos_of_pos hb' _)
  innerZ_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    exact idealGas1D_integrable_comp_snd hh (fun u => Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_exp hb' hm)
  innerZ_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ => Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  innerE_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    exact idealGas1D_integrable_comp_snd hh
      (fun u => (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb' hm)
  innerE_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  boundZ := fun _ => igBoundZ m β
  innerZ_bound := by
    intro V
    apply ae_of_all
    intro x b hb
    have hb : β / 2 < b := Set.mem_Ioi.mp hb
    have hE : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
    have hexp : Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb) hE
      nlinarith [hmul]
    unfold igBoundZ
    rw [abs_of_nonneg hE]
    exact mul_le_mul_of_nonneg_left hexp hE
  boundZ_int := fun V => igBoundZ_integrable hm hh hβ
  innerM1_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    have hE := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => u ^ 2 / (2 * m) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      (integrable_ig_energy_exp hb' hm)
    have h0 := idealGas1D_integrable_comp_snd (m := m) (V := V) hh
      (fun u => (p * V) * Real.exp (-(b * (u ^ 2 / (2 * m)))))
      ((integrable_ig_exp hb' hm).const_mul (p * V))
    have hsum := hE.add h0
    apply hsum.congr
    filter_upwards with x
    simp only [Pi.add_apply, idealGas1D_microEnthalpy]
    ring
  innerM1_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  innerHE_int := by
    intro b hb V
    have hb' : 0 < b := lt_trans (show (0 : ℝ) < β / 2 by linarith) (Set.mem_Ioi.mp hb)
    have h4 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := b / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (u ^ 2 / (2 * m))))) volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy])
  innerHE_meas := by
    intro b hb V
    have hcont : Continuous (fun x : ℝ × ℝ =>
      (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-(b * (x.2 ^ 2 / (2 * m))))) := by
      fun_prop
    exact hcont.aestronglyMeasurable.smul_measure _
  boundInnerM1 := fun V x =>
    (x.2 ^ 2 / (2 * m)) * (x.2 ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m))))
  innerM1_bound := by
    intro V
    by_cases hV : 0 < V
    · apply ae_of_all
      intro x b hb
      have hb : β / 2 < b := Set.mem_Ioi.mp hb
      have hA : 0 ≤ x.2 ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
      have hB : 0 ≤ p * V := (mul_pos hp hV).le
      have hexp : Real.exp (-(b * (x.2 ^ 2 / (2 * m)))) ≤ Real.exp (-((β / 2) * (x.2 ^ 2 / (2 * m)))) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right (le_of_lt hb) hA
        nlinarith [hmul]
      simp only [idealGas1D_microEnthalpy, abs_of_nonneg (mul_nonneg (add_nonneg hA hB) hA)]
      nlinarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg (add_nonneg hA hB) hA)]
    · rw [idealGas1D_phaseMeasure_eq_zero_of_nonpos (le_of_not_gt hV)]
      simp
  boundInnerM1_int := by
    intro V
    have h4 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := (β / 2) / (2 * m)) (by positivity) 2
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m)) * (u ^ 2 / (2 * m) + p * V) * Real.exp (-((β / 2) * (u ^ 2 / (2 * m)))))
        volume := by
      have hsum := (h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / (2 * m)))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply, ig_exp_eq]
      field_simp
      ring
    exact idealGas1D_integrable_comp_snd hh _ hg
  outerW_meas := by
    intro b hb
    exact ig_outerW_meas hm hh (lt_trans (by linarith) (Set.mem_Ioi.mp hb))
  outerW_int := by
    intro b hb
    exact ig_outerW_int hm hh (lt_trans (by linarith) (Set.mem_Ioi.mp hb)) hp
  boundW := igBoundW m h β p
  outerW_bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    intro b hb
    exact ig_innerM1_bound hm hh hβ hp hV (Set.mem_Ioi.mp hb)
  boundW_int := igBoundW_integrable hβ hp
  outerM1_meas := by
    intro b hb
    exact ((idealGas1D_hasDerivAt_weightIntegral hm hh hβ hp (Set.mem_Ioi.mp hb)).1).aestronglyMeasurable
  outerM1_int := fun b hb => (idealGas1D_hasDerivAt_weightIntegral hm hh hβ hp hb).1
  boundOuterM1 := igBoundM1 m h β p
  outerM1_bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    intro b hb
    exact ig_innerM2_bound hm hh hβ hp hV (Set.mem_Ioi.mp hb)
  boundOuterM1_int := igBoundM1_integrable hβ hp
  outerM2_meas := by
    intro b hb
    have hmeas := ((idealGas1D_hasDerivAt_firstMomentIntegral hm hh hβ hp (Set.mem_Ioi.mp hb)).1).aestronglyMeasurable
    have hcont : Continuous (fun V : ℝ =>
      ((V / h) * ((∫ u : ℝ, (u ^ 2 / (2 * m)) ^ 2 * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        2 * (p * V) * (∫ u : ℝ, (u ^ 2 / (2 * m)) * Real.exp (-(b * (u ^ 2 / (2 * m))))) +
        (p * V) ^ 2 * (∫ u : ℝ, Real.exp (-(b * (u ^ 2 / (2 * m))))))) * Real.exp (-(b * p * V))) := by
      fun_prop
    apply (hcont.aestronglyMeasurable.restrict).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    rw [idealGas1D_innerM2_eq hV.le hh (lt_trans (by linarith) (Set.mem_Ioi.mp hb)) hm]
  outerM2_int := fun b hb => (idealGas1D_hasDerivAt_firstMomentIntegral hm hh hβ hp hb).1
  innerM2_int := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
    have h4 := integrable_gauss_nat_pow (a := β / (2 * m)) (by positivity) 4
    have h2 := integrable_gauss_nat_pow (a := β / (2 * m)) (by positivity) 2
    have h0 := integrable_exp_neg_mul_sq' (c := β / (2 * m)) (by positivity)
    have hg : Integrable (fun u : ℝ =>
        (u ^ 2 / (2 * m) + p * V) ^ 2 * Real.exp (-((β / (2 * m)) * u ^ 2))) volume := by
      have hsum := ((h4.const_mul (1 / (4 * m ^ 2))).add (h2.const_mul (p * V / m))).add
        (h0.const_mul ((p * V) ^ 2))
      apply hsum.congr
      filter_upwards with u
      simp only [Pi.add_apply]
      ring
    exact (idealGas1D_integrable_comp_snd hh _ hg).congr (by
      filter_upwards with x
      simp only [idealGas1D_microEnthalpy]
      ring)

/-! ## Exact fluctuation–response values for the 1D ideal gas -/

/-- For the 1D classical ideal gas, `⟨𝓗⟩ = -∂β ln Δ_1 = 5 / (2β)`.

    一维经典理想气体的平均焓 `⟨𝓗⟩ = -∂β ln Δ_1 = 5 / (2β)`。 -/
theorem idealGas1D_meanEnthalpy_eq {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    (idealGas1D m h).meanEnthalpy V₀ β p = 5 / (2 * β) := by
  have hR := idealGas1D_dominatedRegularity hm hh hV₀ hβ hp
  have h1 := npt_mean_enthalpy_eq_neg_deriv_logDelta (idealGas1D m h) hV₀ hR.mem_nhds hR.isOpen
    hR.delta_pos hR.hasDerivAt_weightIntegral
  have hd := (idealGas1D_hasDerivAt_logDelta hV₀ hβ hm hh hp).deriv
  unfold FiberedNPT.logDelta at hd
  rw [h1, hd, neg_neg]

/-- For the 1D classical ideal gas, `Var(𝓗) = ∂²β ln Δ_1 = 5 / (2β²)`.

    一维经典理想气体的焓方差 `Var(𝓗) = ∂²β ln Δ_1 = 5 / (2β²)`。 -/
theorem idealGas1D_varEnthalpy_eq {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    (idealGas1D m h).varEnthalpy V₀ β p = 5 / (2 * β ^ 2) := by
  have hR := idealGas1D_dominatedRegularity hm hh hV₀ hβ hp
  have h2 := npt_var_enthalpy_eq_second_deriv_logDelta (idealGas1D m h) hV₀ hR.mem_nhds hR.isOpen
    hR.delta_pos hR.hasDerivAt_weightIntegral hR.hasDerivAt_firstMomentIntegral
  have hd := (idealGas1D_hasDerivAt_deriv_logDelta hV₀ hβ hm hh hp).deriv
  unfold FiberedNPT.logDelta at hd
  rw [h2, hd]

/-- The 1D classical ideal gas has strictly positive enthalpy variance `Var(𝓗) > 0`.

    一维经典理想气体具有严格正的焓方差 `Var(𝓗) > 0`。 -/
theorem idealGas1D_varEnthalpy_pos {m h V₀ β p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hV₀ : 0 < V₀) (hβ : 0 < β) (hp : 0 < p) :
    0 < (idealGas1D m h).varEnthalpy V₀ β p := by
  rw [idealGas1D_varEnthalpy_eq hm hh hV₀ hβ hp]
  positivity

/-- At `β = 1/(kB*T)`, the 1D ideal gas satisfies `⟨𝓗⟩ = (5/2) * kB * T`,
    `Var(𝓗) = (5/2) * (kB * T)²`, and `C_p = (5/2) * kB > 0`.

    在 `β = 1/(kB*T)` 下，一维理想气体满足 `⟨𝓗⟩ = (5/2) * kB * T`、
    `Var(𝓗) = (5/2) * (kB * T)²`，且 `C_p = (5/2) * kB > 0`。 -/
theorem idealGas1D_fluctuation_response_at_temperature {m h V₀ p kB T : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hV₀ : 0 < V₀) (hp : 0 < p) (hkB : 0 < kB) (hT : 0 < T) :
    (idealGas1D m h).meanEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * kB * T ∧
    (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * (kB * T) ^ 2 ∧
    0 < (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p ∧
    (idealGas1D m h).heatCapacityP kB V₀ p T = (5 / 2 : ℝ) * kB ∧
    0 < (idealGas1D m h).heatCapacityP kB V₀ p T := by
  have hβ : 0 < inverseTemperature kB T := by
    unfold inverseTemperature
    positivity
  have hβT : inverseTemperature kB T = 1 / (kB * T) := rfl
  have hkB' : kB ≠ 0 := ne_of_gt hkB
  have hT' : T ≠ 0 := ne_of_gt hT
  have hm1 := idealGas1D_meanEnthalpy_eq hm hh hV₀ hβ hp
  have hv := idealGas1D_varEnthalpy_eq hm hh hV₀ hβ hp
  have hR := idealGas1D_dominatedRegularity hm hh hV₀ hβ hp
  have hcp := npt_heatCapacityP_eq_var_div (idealGas1D m h) hV₀ hkB hT rfl hR.mem_nhds hR.isOpen
    hR.delta_pos hR.hasDerivAt_weightIntegral hR.hasDerivAt_firstMomentIntegral
  have hmean_val : (idealGas1D m h).meanEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * kB * T := by
    rw [hm1, hβT]
    field_simp
  have hvar_val : (idealGas1D m h).varEnthalpy V₀ (inverseTemperature kB T) p = (5 / 2 : ℝ) * (kB * T) ^ 2 := by
    rw [hv, hβT]
    field_simp
  have hcp_val : (idealGas1D m h).heatCapacityP kB V₀ p T = (5 / 2 : ℝ) * kB := by
    rw [hcp, hv, hβT]
    field_simp
  exact ⟨hmean_val, hvar_val, hvar_val ▸ (by positivity : (0:ℝ) < (5 / 2 : ℝ) * (kB * T) ^ 2),
    hcp_val, hcp_val ▸ (by positivity : (0:ℝ) < (5 / 2 : ℝ) * kB)⟩

end NPT
