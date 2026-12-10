/-
  Theory TH-000169 — Fermi–Dirac and Bose–Einstein Occupation Distributions
  Dilute-limit proof module.

  The card's dilute limit is `exp(β(ε-μ)) ≫ 1`, i.e. the dimensionless
  variable `x = β(ε-μ)` tends to `+∞`.  Equivalently the Maxwell–Boltzmann
  factor `z = exp(-x)` tends to `0`.  This file proves:

  * `mbX_tendsto_zero`: `z → 0` as `x → +∞`;
  * `fdX_div_mbX`, `beX_div_mbX`: the exact ratios
    `f_FD/z = 1/(1+z)` and `f_BE/z = 1/(1-z)`;
  * `fdX_ratio_tendsto`, `beX_ratio_tendsto`: both ratios tend to `1`;
  * `fdX_sub_mbX_tendsto`, `beX_sub_mbX_tendsto`: both absolute differences
    tend to `0`.

  These are precisely the formal content of "both approach the
  Maxwell–Boltzmann form" in the dilute high-energy limit.

  理论卡 TH-000169 —— Fermi–Dirac 与 Bose–Einstein 占据分布，稀薄极限证明模块。

  理论卡的稀薄极限为 `exp(β(ε-μ)) ≫ 1`，即无量纲变量 `x = β(ε-μ)` 趋于
  `+∞`；等价地 Maxwell–Boltzmann 因子 `z = exp(-x)` 趋于 `0`。本文件证明：

  * `mbX_tendsto_zero`：当 `x → +∞` 时 `z → 0`；
  * `fdX_div_mbX`、`beX_div_mbX`：精确比值
    `f_FD/z = 1/(1+z)` 与 `f_BE/z = 1/(1-z)`；
  * `fdX_ratio_tendsto`、`beX_ratio_tendsto`：两个比值均趋于 `1`；
  * `fdX_sub_mbX_tendsto`、`beX_sub_mbX_tendsto`：两个绝对差均趋于 `0`。

  这些正是“在稀薄高能极限下两者均趋于 Maxwell–Boltzmann 形式”的形式化内容。
-/
import Proofs.Core

open Filter Topology

namespace FDBE

/-- The Maxwell–Boltzmann factor tends to zero as `x → +∞`. -/
lemma mbX_tendsto_zero : Tendsto mbX atTop (𝓝 0) := by
  unfold mbX
  exact Real.tendsto_exp_neg_atTop_nhds_zero

/-- The Fermi–Dirac to Maxwell–Boltzmann ratio is `1/(1+z)`. -/
lemma fdX_div_mbX (x : ℝ) : fdX x / mbX x = 1 / (1 + mbX x) := by
  have hm : mbX x ≠ 0 := by unfold mbX; exact Real.exp_ne_zero _
  have h : 1 + mbX x ≠ 0 := by unfold mbX; positivity
  unfold fdX mbX
  rw [Real.exp_neg]
  field_simp

/-- The Bose–Einstein to Maxwell–Boltzmann ratio is `1/(1-z)` for `x ≠ 0`. -/
lemma beX_div_mbX (x : ℝ) (hx : x ≠ 0) : beX x / mbX x = 1 / (1 - mbX x) := by
  have hm : mbX x ≠ 0 := by unfold mbX; exact Real.exp_ne_zero _
  have hm1 : mbX x ≠ 1 := by
    intro h
    unfold mbX at h
    have h0 : Real.exp (-x) = Real.exp 0 := by simpa using h
    have : -x = 0 := Real.exp_injective h0
    exact hx (by linarith)
  have h : 1 - mbX x ≠ 0 := sub_ne_zero.mpr (Ne.symm hm1)
  unfold beX mbX
  rw [Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h1 : Real.exp x - 1 ≠ 0 := by
    intro hh
    have : Real.exp x = 1 := by linarith
    have h0 : Real.exp x = Real.exp 0 := by simpa using this
    exact hx (Real.exp_injective h0)
  have h2 : 1 - (Real.exp x)⁻¹ ≠ 0 := by
    intro hh
    have : (Real.exp x)⁻¹ = 1 := by linarith
    have hx1 : Real.exp x = 1 := inv_eq_one.mp this
    have h0 : Real.exp x = Real.exp 0 := by simpa using hx1
    exact hx (Real.exp_injective h0)
  field_simp [he, h1, h2]

/-- In the dilute limit the Fermi–Dirac occupation approaches the
Maxwell–Boltzmann factor: the ratio tends to one. -/
lemma fdX_ratio_tendsto : Tendsto (fun x => fdX x / mbX x) atTop (𝓝 1) := by
  have hden : Tendsto (fun x => 1 + mbX x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add mbX_tendsto_zero
  have h : Tendsto (fun x => 1 / (1 + mbX x)) atTop (𝓝 (1 / (1 + 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  have h' : Tendsto (fun x => 1 / (1 + mbX x)) atTop (𝓝 1) := by simpa using h
  exact h'.congr' (Eventually.of_forall fun x => (fdX_div_mbX x).symm)

/-- In the dilute limit the Bose–Einstein occupation approaches the
Maxwell–Boltzmann factor: the ratio tends to one. -/
lemma beX_ratio_tendsto : Tendsto (fun x => beX x / mbX x) atTop (𝓝 1) := by
  have hden : Tendsto (fun x => 1 - mbX x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub mbX_tendsto_zero
  have h : Tendsto (fun x => 1 / (1 - mbX x)) atTop (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  have h' : Tendsto (fun x => 1 / (1 - mbX x)) atTop (𝓝 1) := by simpa using h
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  exact (beX_div_mbX x hx).symm

/-- The absolute difference between the Fermi–Dirac and Maxwell–Boltzmann
occupations tends to zero in the dilute limit. -/
lemma fdX_sub_mbX_tendsto : Tendsto (fun x => fdX x - mbX x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x => (mbX x)^2) atTop (𝓝 0) := by
    simpa [pow_two] using mbX_tendsto_zero.mul mbX_tendsto_zero
  have hden : Tendsto (fun x => 1 + mbX x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add mbX_tendsto_zero
  have h : Tendsto (fun x => -((mbX x)^2 / (1 + mbX x))) atTop (𝓝 (-(0 / (1 + 0)))) :=
    (hsq.div hden (by norm_num)).neg
  have h' : Tendsto (fun x => -((mbX x)^2 / (1 + mbX x))) atTop (𝓝 0) := by simpa using h
  exact h'.congr' (Eventually.of_forall fun x => (fdX_sub_mbX x).symm)

/-- The absolute difference between the Bose–Einstein and Maxwell–Boltzmann
occupations tends to zero in the dilute limit. -/
lemma beX_sub_mbX_tendsto : Tendsto (fun x => beX x - mbX x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x => (mbX x)^2) atTop (𝓝 0) := by
    simpa [pow_two] using mbX_tendsto_zero.mul mbX_tendsto_zero
  have hden : Tendsto (fun x => 1 - mbX x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub mbX_tendsto_zero
  have h : Tendsto (fun x => (mbX x)^2 / (1 - mbX x)) atTop (𝓝 (0 / (1 - 0))) :=
    hsq.div hden (by norm_num)
  have h' : Tendsto (fun x => (mbX x)^2 / (1 - mbX x)) atTop (𝓝 0) := by simpa using h
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  exact (beX_sub_mbX x hx).symm

end FDBE
