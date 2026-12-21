import Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Boltzmann Cumulants, Variance Non-Negativity, and the Temperature Chain Rule

This file proves the measure-space and one-variable calculus core of the NPT
fluctuation–response identities:

* `NPT.hasDerivAt_log_partition` — if `W' = -M₁` on an open neighborhood of `β`
  and `W ≠ 0` there, then `d/dβ ln W = -(M₁ / W)`.
* `NPT.hasDerivAt_deriv_log_partition` — if additionally `M₁' = -M₂` at `β`,
  then `d/dβ [d/dβ ln W] = M₂ / W - (M₁ / W)²`.
* `NPT.variance_eq_centered_div` and `NPT.variance_nonneg_of_integrable` —
  for a nonnegative weight `w` with finite zeroth, first, and second moments and
  `0 < ∫ w`, the variance `M₂/Z - (M₁/Z)²` equals the normalized centered second
  moment `∫ (H - M₁/Z)² w / Z` and is therefore nonnegative.
* `NPT.hasDerivAt_inverseTemperature` and `NPT.hasDerivAt_heatCapacity_of_mean` —
  the chain rule `dβ/dT = -1/(kB * T²)` turning `∂⟨𝓗⟩/∂β = -Var(𝓗)` into
  `C_p = Var(𝓗) / (kB * T²)`.

本文件证明 NPT 涨落–响应恒等式的测度论与单变量微积分核心：Boltzmann 配分函数的
一阶、二阶对数导数（累积量），由中心化二阶矩积分非负性得到方差非负，以及由
`dβ/dT = -1/(kB*T²)` 将 `∂⟨𝓗⟩/∂β = -Var(𝓗)` 转化为 `C_p = Var(𝓗)/(kB*T²)` 的链式法则。
-/

noncomputable section

open MeasureTheory Topology

namespace NPT

/-! ## First and second logarithmic derivatives of a Boltzmann partition function -/

/-- If `W` has derivative `-M₁` on an open neighborhood `s` of `β` and `W` is
    nonzero on `s`, then `ln ∘ W` has derivative `-(M₁ β / W β)` at `β`.

    若 `W` 在 `β` 的某开邻域 `s` 上以 `-M₁` 为导数且在该邻域上非零，则 `ln ∘ W`
    在 `β` 处的导数为 `-(M₁ β / W β)`。 -/
theorem hasDerivAt_log_partition {W M1 : ℝ → ℝ} {β : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (_hso : IsOpen s)
    (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b) :
    HasDerivAt (fun b => Real.log (W b)) (-(M1 β / W β)) β := by
  have hβ : β ∈ s := mem_of_mem_nhds hs
  have h := (h1 β hβ).log (hW β hβ)
  simpa only [neg_div] using h

/-- On the open neighborhood `s`, the derivative of `ln ∘ W` equals `-(M₁ / W)`.

    在开邻域 `s` 上，`ln ∘ W` 的导数等于 `-(M₁ / W)`。 -/
theorem deriv_log_partition_mem {W M1 : ℝ → ℝ} {s : Set ℝ}
    (hso : IsOpen s) (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b)
    {b : ℝ} (hb : b ∈ s) :
    deriv (fun b' => Real.log (W b')) b = -(M1 b / W b) := by
  have hs_b : s ∈ 𝓝 b := hso.mem_nhds hb
  have h := (h1 b hb).log (hW b hb)
  simpa only [neg_div] using h.deriv

/-- Second logarithmic derivative of a Boltzmann partition function:
    if `W' = -M₁` on an open neighborhood `s` of `β` with `W ≠ 0` on `s`, and
    `M₁' = -M₂` at `β`, then `d/dβ [d/dβ ln W] = M₂/W - (M₁/W)²` at `β`.

    Boltzmann 配分函数的二阶对数导数：若在 `β` 的开邻域 `s` 上 `W' = -M₁` 且 `W ≠ 0`，
    且在 `β` 处 `M₁' = -M₂`，则在 `β` 处 `d/dβ [d/dβ ln W] = M₂/W - (M₁/W)²`。 -/
theorem hasDerivAt_deriv_log_partition {W M1 M2 : ℝ → ℝ} {β : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (hso : IsOpen s)
    (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b)
    (h2 : HasDerivAt M1 (-M2 β) β) :
    HasDerivAt (deriv (fun b => Real.log (W b)))
      (M2 β / W β - (M1 β / W β) ^ 2) β := by
  have hβ : β ∈ s := mem_of_mem_nhds hs
  have hWβ : W β ≠ 0 := hW β hβ
  have hdiv := h2.div (h1 β hβ) hWβ
  have hneg := hdiv.neg
  have hderiv_eq : deriv (fun b => Real.log (W b)) =ᶠ[𝓝 β] fun b => -(M1 b / W b) := by
    filter_upwards [hs] with b hb
    exact deriv_log_partition_mem hso hW h1 hb
  have hcongr := hneg.congr_of_eventuallyEq hderiv_eq
  have hval : -((-M2 β * W β - M1 β * -M1 β) / W β ^ 2) =
      M2 β / W β - (M1 β / W β) ^ 2 := by
    field_simp
    ring
  rw [hval] at hcongr
  simpa only [Pi.neg_apply, Pi.div_apply] using hcongr

/-- Combining the first and second logarithmic derivative identities gives
    `∂β ⟨𝓗⟩ = -Var(𝓗)` at `β`.

    结合一阶与二阶对数导数恒等式可得 `∂β ⟨𝓗⟩ = -Var(𝓗)`。 -/
theorem hasDerivAt_meanH_of_boltzmann {W M1 M2 : ℝ → ℝ} {β : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 β) (_hso : IsOpen s)
    (hW : ∀ b ∈ s, W b ≠ 0) (h1 : ∀ b ∈ s, HasDerivAt W (-M1 b) b)
    (h2 : HasDerivAt M1 (-M2 β) β) :
    HasDerivAt (fun b => M1 b / W b) (-(M2 β / W β - (M1 β / W β) ^ 2)) β := by
  have hβ : β ∈ s := mem_of_mem_nhds hs
  have hWβ : W β ≠ 0 := hW β hβ
  have hdiv := h2.div (h1 β hβ) hWβ
  have hval : (-M2 β * W β - M1 β * -M1 β) / W β ^ 2 =
      -(M2 β / W β - (M1 β / W β) ^ 2) := by
    field_simp
    ring
  rw [hval] at hdiv
  exact hdiv

/-! ## Variance as a normalized centered second moment -/

/-- Expansion of the centered second moment under a nonnegative weight:
    `∫ (H - c)² w = ∫ H² w - 2 c ∫ H w + c² ∫ w`.

    非负权重下中心化二阶矩的展开式：`∫ (H - c)² w = ∫ H² w - 2 c ∫ H w + c² ∫ w`。 -/
theorem integral_centered_sq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H w : Ω → ℝ} {c : ℝ}
    (hInt0 : Integrable w μ)
    (hInt1 : Integrable (fun ω => H ω * w ω) μ)
    (hInt2 : Integrable (fun ω => (H ω) ^ 2 * w ω) μ) :
    (∫ ω, (H ω - c) ^ 2 * w ω ∂μ) =
      (∫ ω, (H ω) ^ 2 * w ω ∂μ) - 2 * c * (∫ ω, H ω * w ω ∂μ) +
        c ^ 2 * (∫ ω, w ω ∂μ) := by
  have hfun : (fun ω => (H ω - c) ^ 2 * w ω) =
      fun ω => ((H ω) ^ 2 * w ω - (2 * c) * (H ω * w ω)) + c ^ 2 * w ω := by
    funext ω
    ring
  rw [hfun, integral_add (f := fun ω => (H ω) ^ 2 * w ω - (2 * c) * (H ω * w ω))
      (g := fun ω => c ^ 2 * w ω) (by exact hInt2.sub (hInt1.const_mul (2 * c)))
      (hInt0.const_mul (c ^ 2)),
    integral_sub hInt2 (hInt1.const_mul (2 * c)), integral_const_mul, integral_const_mul]

/-- The variance `M₂/Z - (M₁/Z)²` equals the centered second moment divided by `Z`.

    方差 `M₂/Z - (M₁/Z)²` 等于中心化二阶矩除以 `Z`。 -/
theorem variance_eq_centered_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H w : Ω → ℝ}
    (hZ : (∫ ω, w ω ∂μ) ≠ 0)
    (hInt0 : Integrable w μ)
    (hInt1 : Integrable (fun ω => H ω * w ω) μ)
    (hInt2 : Integrable (fun ω => (H ω) ^ 2 * w ω) μ) :
    (∫ ω, (H ω) ^ 2 * w ω ∂μ) / (∫ ω, w ω ∂μ) -
        ((∫ ω, H ω * w ω ∂μ) / (∫ ω, w ω ∂μ)) ^ 2 =
      (∫ ω, (H ω - (∫ ω, H ω * w ω ∂μ) / (∫ ω, w ω ∂μ)) ^ 2 * w ω ∂μ) /
        (∫ ω, w ω ∂μ) := by
  rw [integral_centered_sq_mul hInt0 hInt1 hInt2]
  field_simp
  ring

/-- Non-negativity of the Boltzmann-weighted variance from finiteness of the
    first and second moments and positivity of the partition integral.

    由一阶、二阶矩有限及配分积分为正，证明 Boltzmann 加权方差非负。 -/
theorem variance_nonneg_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H w : Ω → ℝ}
    (hw : 0 ≤ w) (hZ : 0 < ∫ ω, w ω ∂μ)
    (hInt0 : Integrable w μ)
    (hInt1 : Integrable (fun ω => H ω * w ω) μ)
    (hInt2 : Integrable (fun ω => (H ω) ^ 2 * w ω) μ) :
    0 ≤ (∫ ω, (H ω) ^ 2 * w ω ∂μ) / (∫ ω, w ω ∂μ) -
        ((∫ ω, H ω * w ω ∂μ) / (∫ ω, w ω ∂μ)) ^ 2 := by
  rw [variance_eq_centered_div (ne_of_gt hZ) hInt0 hInt1 hInt2]
  apply div_nonneg _ (le_of_lt hZ)
  apply integral_nonneg
  intro ω
  exact mul_nonneg (sq_nonneg _) (hw ω)

/-! ## Temperature chain rule for `C_p` -/

/-- Derivative of the inverse temperature `β(T) = 1 / (kB * T)`:
    `dβ/dT = -1 / (kB * T²)`.

    逆温 `β(T) = 1 / (kB * T)` 的导数：`dβ/dT = -1 / (kB * T²)`。 -/
theorem hasDerivAt_inverseTemperature {kB T : ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T' => inverseTemperature kB T') (-1 / (kB * T ^ 2)) T := by
  have hlin : HasDerivAt (fun T' => kB * T') kB T := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id T).const_mul kB
  have h := (hasDerivAt_const T (1 : ℝ)).div hlin (mul_ne_zero hkB hT)
  have hval : (0 * (kB * T) - 1 * kB) / (kB * T) ^ 2 = -1 / (kB * T ^ 2) := by
    field_simp
    ring
  rw [hval] at h
  exact h

/-- Chain rule from `∂⟨𝓗⟩/∂β = -Var(𝓗)` at `β = 1/(kB * T)` to
    `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗) / (kB * T²)`.

    由 `β = 1/(kB*T)` 处的 `∂⟨𝓗⟩/∂β = -Var(𝓗)` 经链式法则得到
    `C_p = (∂⟨𝓗⟩/∂T)_{N,p} = Var(𝓗)/(kB*T²)`。 -/
theorem hasDerivAt_heatCapacity_of_mean {meanH : ℝ → ℝ} {VarH kB T β : ℝ}
    (hmean : HasDerivAt meanH (-VarH) β) (hβ : β = inverseTemperature kB T)
    (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (fun T' => meanH (inverseTemperature kB T'))
      (VarH / (kB * T ^ 2)) T := by
  subst hβ
  have hβderiv := hasDerivAt_inverseTemperature (ne_of_gt hkB) (ne_of_gt hT)
  have hcomp := hmean.comp T hβderiv
  have hval : -VarH * (-1 / (kB * T ^ 2)) = VarH / (kB * T ^ 2) := by
    field_simp
  rwa [hval] at hcomp

end NPT
