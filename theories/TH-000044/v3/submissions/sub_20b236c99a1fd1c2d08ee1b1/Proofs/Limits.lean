import Proofs.Properties

/-!
# 极限与线性化 / Limits and the linearized form

【中文】卡片的后三条结论：低压极限 `θ(P)/P → K`（`P → 0⁺`）、高压饱和极限
`lim_{P→∞} θ(P) = 1`，以及 `P > 0` 时的线性化关系 `P/θ = 1/K + P`。证明使用恒等式
`θ(P) = 1 − 1/(1 + K·P)` 与 `θ(P)/P = K/(1 + K·P)`（`P > 0`），再调用 `Tendsto` 的标准引理。

[English] The last three card conclusions: the low-pressure limit `θ(P)/P → K` as `P → 0⁺`, the
high-pressure saturation limit `lim_{P→∞} θ(P) = 1`, and the linearized relation `P/θ = 1/K + P`
for `P > 0`. The proofs use the identities `θ(P) = 1 − 1/(1 + K·P)` and
`θ(P)/P = K/(1 + K·P)` (`P > 0`) together with the standard `Tendsto` lemmas.
-/

namespace Langmuir

open Filter

/-- 【中文】恒等式 `θ(P) = 1 − 1/(1 + K·P)`（分母非零时）。
[English] The identity `θ(P) = 1 − 1/(1 + K·P)` (whenever the denominator is nonzero). -/
theorem theta_eq_one_sub {K P : ℝ} (hden : 1 + K * P ≠ 0) : theta K P = 1 - 1 / (1 + K * P) := by
  unfold theta
  field_simp [hden]
  ring

/--
【中文】低压极限：`K > 0` 时 `θ(P)/P → K`（`P → 0⁺`）。右极限以 `nhdsWithin 0 (Ioi 0)` 表述。

[English] Low-pressure limit: for `K > 0`, `θ(P)/P → K` as `P → 0⁺`. The right-hand limit is
expressed with `nhdsWithin 0 (Ioi 0)`.
-/
theorem tendsto_theta_div_P_nhdsWithin {K : ℝ} (hK : 0 < K) :
    Tendsto (fun P => theta K P / P) (nhdsWithin 0 (Set.Ioi 0)) (nhds K) := by
  -- 在 `P > 0` 上：`θ(P)/P = K / (1 + K·P)`。  On `P > 0`: `θ(P)/P = K / (1 + K·P)`.
  have heq : (fun P : ℝ => theta K P / P) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun P => K / (1 + K * P) := by
    filter_upwards [self_mem_nhdsWithin] with P hP
    have hP0 : P ≠ 0 := (Set.mem_Ioi.mp hP).ne'
    rw [theta, div_div]
    field_simp [hP0]
  rw [tendsto_congr' heq]
  -- `K / (1 + K·P)` 在 `0` 处连续，取值为 `K`。
  have hnz : (1 : ℝ) + K * 0 ≠ 0 := by simp
  have hval : K / (1 + K * 0) = K := by simp
  have hcont : ContinuousAt (fun P : ℝ => K / (1 + K * P)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hnz
  have h := hcont.tendsto
  rw [hval] at h
  exact h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/--
【中文】高压饱和极限：`K > 0` 时 `lim_{P→∞} θ(P) = 1`。

[English] High-pressure saturation limit: for `K > 0`, `lim_{P→∞} θ(P) = 1`.
-/
theorem tendsto_theta_atTop {K : ℝ} (hK : 0 < K) : Tendsto (theta K) atTop (nhds 1) := by
  -- 对所有 `P ≥ 0`（从而在 `atTop` 上最终成立）：`θ(P) = 1 − (1 + K·P)⁻¹`。
  have heq : (theta K) =ᶠ[atTop] fun P : ℝ => 1 - (1 + K * P)⁻¹ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with P hP
    rw [theta_eq_one_sub (ne_of_gt (one_add_mul_pos_of_nonneg hK hP)), one_div]
  rw [tendsto_congr' heq]
  -- `1 + K·P → ∞`，故 `(1 + K·P)⁻¹ → 0`。  `1 + K·P → ∞`, hence `(1 + K·P)⁻¹ → 0`.
  have hmul : Tendsto (fun P : ℝ => K * P) atTop atTop :=
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop).const_mul_atTop hK
  have h1 : Tendsto (fun P : ℝ => 1 + K * P) atTop atTop :=
    (tendsto_congr (fun P => add_comm (K * P) 1)).1 (tendsto_atTop_add_const_right atTop 1 hmul)
  have hinv : Tendsto (fun P : ℝ => (1 + K * P)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp h1
  have h3 := hinv.const_sub (1 : ℝ)
  rwa [sub_zero] at h3

/--
【中文】线性化关系：`K > 0`、`P > 0` 时 `P/θ = 1/K + P`。

[English] The linearized relation: for `K > 0` and `P > 0`, `P/θ = 1/K + P`.
-/
theorem theta_linearization {K P : ℝ} (hK : 0 < K) (hP : 0 < P) : P / theta K P = 1 / K + P := by
  have hKP : 0 < K * P := mul_pos hK hP
  have hden := one_add_mul_pos_of_nonneg hK hP.le
  have hθ : theta K P ≠ 0 := div_ne_zero hKP.ne' hden.ne'
  -- 两侧同乘 `θ`：`P = (1/K + P)·θ`。  Multiply both sides by `θ`: `P = (1/K + P)·θ`.
  rw [div_eq_iff hθ]
  -- 通分：`1/K + P = (1 + K·P)/K`。  Common denominator: `1/K + P = (1 + K·P)/K`.
  have hsum : (1 : ℝ) / K + P = (1 + K * P) / K := by
    rw [add_div, mul_div_cancel_left₀ _ hK.ne']
  rw [hsum]
  unfold theta
  -- 约去 `1 + K·P` 与 `K`。  Cancel `1 + K·P` and `K`.
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hden.ne']
  exact (mul_div_cancel_left₀ P hK.ne').symm

end Langmuir
