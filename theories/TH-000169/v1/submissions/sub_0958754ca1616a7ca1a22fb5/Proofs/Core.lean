/-
  Theory TH-000169 — Fermi–Dirac and Bose–Einstein Occupation Distributions
  Core proof module.

  This file collects the algebraic and order-theoretic facts about the
  closed-form occupation functions:

  * `fdX_eq_mbX_div`, `beX_eq_mbX_div`: the common Bernoulli/geometric form
    `f_FD = z/(1+z)` and `f_BE = z/(1-z)` with `z = exp(-x)`.
  * `fdX_sub_mbX`, `beX_sub_mbX`: the exact dilute-limit error identities
    `f_FD - f_MB = -z²/(1+z)` and `f_BE - f_MB = z²/(1-z)`.
  * `fdX_nonneg`, `fdX_le_one`: the Fermi–Dirac range `0 ≤ f_FD ≤ 1`.
  * `beX_pos_of_denom_pos`, `fBE_pos_of_denom_pos`: bosonic positivity under
    the card's explicit positive-denominator hypothesis.
  * `beX_unbounded`, `fBE_unbounded`: the Bose–Einstein occupation has no
    finite upper bound as the energy approaches the chemical potential from
    above.
  * `fdX_lt_mbX`, `mbX_lt_beX`: both quantum occupations differ from the
    Maxwell–Boltzmann factor away from the dilute limit.

  理论卡 TH-000169 —— Fermi–Dirac 与 Bose–Einstein 占据分布，核心证明模块。

  本文件收集关于闭式占据函数的代数与序关系事实：

  * `fdX_eq_mbX_div`、`beX_eq_mbX_div`：共同的 Bernoulli/几何形式
    `f_FD = z/(1+z)` 与 `f_BE = z/(1-z)`，其中 `z = exp(-x)`。
  * `fdX_sub_mbX`、`beX_sub_mbX`：稀薄极限误差恒等式
    `f_FD - f_MB = -z²/(1+z)` 与 `f_BE - f_MB = z²/(1-z)`。
  * `fdX_nonneg`、`fdX_le_one`：Fermi–Dirac 取值范围 `0 ≤ f_FD ≤ 1`。
  * `beX_pos_of_denom_pos`、`fBE_pos_of_denom_pos`：在理论卡明确的正分母
    假设下玻色占据为正。
  * `beX_unbounded`、`fBE_unbounded`：当能量从上方趋近化学势时，
    Bose–Einstein 占据没有有限上界。
  * `fdX_lt_mbX`、`mbX_lt_beX`：远离稀薄极限时两种量子占据均不同于
    Maxwell–Boltzmann 因子。
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions

namespace FDBE

/-! ### Basic positivity and monotonicity -/

/-- The Maxwell–Boltzmann factor is positive. -/
lemma mbX_pos (x : ℝ) : 0 < mbX x := by
  unfold mbX
  positivity

/-- The Fermi–Dirac occupation is nonnegative. -/
lemma fdX_nonneg (x : ℝ) : 0 ≤ fdX x :=
  le_of_lt (by unfold fdX; positivity)

/-- The Fermi–Dirac occupation is at most one. -/
lemma fdX_le_one (x : ℝ) : fdX x ≤ 1 := by
  unfold fdX
  rw [div_le_one (by positivity)]
  linarith [Real.exp_pos x]

/-- The Maxwell–Boltzmann factor is below one for positive `x`. -/
lemma mbX_lt_one_of_pos (x : ℝ) (hx : 0 < x) : mbX x < 1 := by
  unfold mbX
  rw [Real.exp_neg]
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  simpa [one_div] using (div_lt_one (Real.exp_pos x)).2 he

/-! ### Common exponential form and dilute-limit error identities -/

/-- Fermi–Dirac occupation in terms of `z = exp(-x)`:
`f_FD = z / (1 + z)`. -/
lemma fdX_eq_mbX_div (x : ℝ) : fdX x = mbX x / (1 + mbX x) := by
  unfold fdX mbX
  rw [Real.exp_neg]
  field_simp

/-- Bose–Einstein occupation in terms of `z = exp(-x)` for `x ≠ 0`:
`f_BE = z / (1 - z)`. -/
lemma beX_eq_mbX_div (x : ℝ) (hx : x ≠ 0) : beX x = mbX x / (1 - mbX x) := by
  unfold beX mbX
  rw [Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h1 : Real.exp x - 1 ≠ 0 := by
    intro h
    have : Real.exp x = 1 := by linarith
    have h0 : Real.exp x = Real.exp 0 := by simpa using this
    exact hx (Real.exp_injective h0)
  have h2 : 1 - (Real.exp x)⁻¹ ≠ 0 := by
    intro h
    have : (Real.exp x)⁻¹ = 1 := by linarith
    have hx1 : Real.exp x = 1 := inv_eq_one.mp this
    have h0 : Real.exp x = Real.exp 0 := by simpa using hx1
    exact hx (Real.exp_injective h0)
  field_simp [he, h1, h2]

/-- Exact dilute-limit error for fermions:
`f_FD - f_MB = - z² / (1 + z)` with `z = exp(-x)`. -/
lemma fdX_sub_mbX (x : ℝ) : fdX x - mbX x = -((mbX x)^2 / (1 + mbX x)) := by
  have h : 1 + mbX x ≠ 0 := by
    have := mbX_pos x
    positivity
  unfold fdX mbX
  rw [Real.exp_neg]
  field_simp
  ring

/-- Exact dilute-limit error for bosons:
`f_BE - f_MB = z² / (1 - z)` with `z = exp(-x)`, for `x ≠ 0`. -/
lemma beX_sub_mbX (x : ℝ) (hx : x ≠ 0) :
    beX x - mbX x = (mbX x)^2 / (1 - mbX x) := by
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
  ring

/-! ### Comparison with the Maxwell–Boltzmann factor -/

/-- The Fermi–Dirac occupation is strictly below the Maxwell–Boltzmann factor. -/
lemma fdX_lt_mbX (x : ℝ) : fdX x < mbX x := by
  rw [fdX_eq_mbX_div x]
  have hm : 0 < mbX x := mbX_pos x
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + mbX x)]
  nlinarith [sq_nonneg (mbX x)]

/-- The Maxwell–Boltzmann factor is below the Bose–Einstein occupation in the
allowed region `x > 0`. -/
lemma mbX_lt_beX (x : ℝ) (hx : 0 < x) : mbX x < beX x := by
  rw [beX_eq_mbX_div x (ne_of_gt hx)]
  have hm : 0 < mbX x := mbX_pos x
  have hm1 : mbX x < 1 := mbX_lt_one_of_pos x hx
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - mbX x)]
  nlinarith [sq_nonneg (mbX x)]

/-! ### Bosonic positivity and unboundedness -/

/-- The Bose–Einstein occupation is positive when its denominator is positive. -/
lemma beX_pos_of_denom_pos (x : ℝ) (h : 0 < Real.exp x - 1) : 0 < beX x := by
  unfold beX
  exact div_pos one_pos h

/-- For positive `x`, the Bose–Einstein denominator `exp x - 1` is positive and
hence `f_BE(x) > 0`. -/
lemma beX_pos_of_pos (x : ℝ) (hx : 0 < x) : 0 < beX x := by
  unfold beX
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  exact div_pos one_pos (by linarith)

/-- The Bose–Einstein occupation is unbounded above on `x > 0`.  For every
bound `C`, the explicit witness `x = log(1 + 1/(C+1))` (for `C ≥ 0`) satisfies
`C < f_BE(x)`.

Bose–Einstein 占据在 `x > 0` 上无上界。对任意上界 `C`，当 `C ≥ 0` 时显式
见证 `x = log(1 + 1/(C+1))` 满足 `C < f_BE(x)`。
-/
lemma beX_unbounded : ∀ C : ℝ, ∃ x : ℝ, 0 < x ∧ C < beX x := by
  intro C
  by_cases hC : C < 0
  · refine ⟨1, by norm_num, ?_⟩
    have hpos : 0 < beX 1 := beX_pos_of_pos 1 (by norm_num)
    linarith
  · have hC0 : 0 ≤ C := le_of_not_gt hC
    have hC1 : 0 < C + 1 := by linarith
    refine ⟨Real.log (1 + 1/(C+1)), ?_, ?_⟩
    · have hfrac : 0 < 1/(C+1) := by positivity
      exact Real.log_pos (by linarith)
    · have harg : 0 < 1 + 1/(C+1) := by positivity
      have hexp : Real.exp (Real.log (1 + 1/(C+1))) = 1 + 1/(C+1) := Real.exp_log harg
      unfold beX
      rw [hexp]
      have hden : 1 + 1/(C+1) - 1 = 1/(C+1) := by ring
      rw [hden]
      field_simp
      linarith

/-- The Bose–Einstein denominator is positive exactly when `μ < ε`, for a
positive inverse temperature `β`. -/
lemma boseDenom_pos_iff (β ε μ : ℝ) (hβ : 0 < β) :
    0 < boseDenom β ε μ ↔ μ < ε := by
  unfold boseDenom
  rw [sub_pos, Real.one_lt_exp_iff, mul_pos_iff_of_pos_left hβ]
  constructor <;> intro h <;> linarith

/-! ### Physical-variable versions -/

lemma fFD_bounds (β ε μ : ℝ) : 0 ≤ fFD β ε μ ∧ fFD β ε μ ≤ 1 :=
  ⟨fdX_nonneg _, fdX_le_one _⟩

lemma fBE_pos_of_denom_pos (β ε μ : ℝ) (h : 0 < boseDenom β ε μ) :
    0 < fBE β ε μ := by
  simpa [fBE, boseDenom] using beX_pos_of_denom_pos (β * (ε - μ)) h

lemma fBE_pos_of_lt (β ε μ : ℝ) (hβ : 0 < β) (h : μ < ε) : 0 < fBE β ε μ := by
  have hx : 0 < β * (ε - μ) := mul_pos hβ (by linarith)
  simpa [fBE] using beX_pos_of_pos (β * (ε - μ)) hx

lemma fBE_unbounded (β μ : ℝ) (hβ : 0 < β) :
    ∀ C : ℝ, ∃ ε : ℝ, μ < ε ∧ C < fBE β ε μ := by
  intro C
  obtain ⟨x, hx, hCx⟩ := beX_unbounded C
  refine ⟨μ + x / β, ?_, ?_⟩
  · have : 0 < x / β := div_pos hx hβ
    linarith
  · have hsub : (μ + x / β) - μ = x / β := by ring
    have harg : β * (x / β) = x := by field_simp
    rw [fBE, hsub, harg]
    exact hCx

end FDBE
