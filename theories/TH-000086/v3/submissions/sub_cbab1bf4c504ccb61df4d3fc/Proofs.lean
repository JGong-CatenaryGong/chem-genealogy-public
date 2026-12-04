/-
  Theory TH-000086 — Lennard-Jones equilibrium and well-depth relations
  Proof module.

  This module proves the algebraic and calculus lemmas behind the card:
  positivity of `r_m`, the sixth-power identity `r_m^6 = 2σ^6`, the zero at
  `σ`, the well depth at `r_m`, the limit at infinity, the first and second
  derivative formulas, and the equivalence of the two parametrizations.

  理论卡 TH-000086 —— Lennard-Jones 平衡距离与势阱深度关系，证明模块。

  本模块证明理论卡背后的代数与微积分引理：`r_m` 的正性、六次幂恒等式
  `r_m^6 = 2σ^6`、在 `σ` 处的零点、在 `r_m` 处的势阱深度、无穷远极限、
  一阶与二阶导数公式，以及两种参数化形式的等价性。
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Filter
open scoped Topology
namespace LJ

/-- `r_m` is positive whenever `σ` is positive.

只要 `σ` 为正，`r_m` 就为正。 -/
lemma rm_pos {σ : ℝ} (hσ : 0 < σ) : 0 < rm σ := by
  unfold rm
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hσ

/-- Sixth-power identity `r_m^6 = 2σ^6`, the bridge between the two common
Lennard-Jones parametrizations.

六次幂恒等式 `r_m^6 = 2σ^6`，它是两种常用 Lennard-Jones 参数化之间的桥梁。 -/
lemma rm_pow_six (σ : ℝ) : (rm σ)^6 = 2 * σ^6 := by
  unfold rm
  rw [mul_pow]
  have h2 : ((2 : ℝ) ^ (1/6 : ℝ))^6 = 2 := by
    rw [← Real.rpow_natCast ((2:ℝ)^(1/6:ℝ)) 6]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h2]

/-- The zero-crossing distance: `V(σ) = 0` for nonzero `σ`.

零交叉距离：对非零 `σ`，`V(σ) = 0`。 -/
lemma V_sigma (ε σ : ℝ) (hσ : σ ≠ 0) : V ε σ σ = 0 := by
  unfold V
  field_simp [hσ]
  ring

/-- The well depth: `V(r_m) = -ε` for positive `σ`.

势阱深度：对正 `σ`，`V(r_m) = -ε`。 -/
lemma V_rm (ε σ : ℝ) (hσ : 0 < σ) : V ε σ (rm σ) = -ε := by
  have hrm : 0 < rm σ := rm_pos hσ
  have hratio : (σ / rm σ)^6 = 1/2 := by
    rw [div_pow, rm_pow_six]
    field_simp [hσ.ne']
  unfold V
  rw [show (σ / rm σ)^12 = ((σ / rm σ)^6)^2 by ring]
  rw [hratio]
  norm_num
  ring

/-- The pair potential tends to zero at infinite separation.

无穷远分离时对势趋于零。 -/
lemma tendsto_V (ε σ : ℝ) : Tendsto (V ε σ) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => σ / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h12 : Tendsto (fun r : ℝ => (σ / r)^12) atTop (𝓝 0) := by
    simpa using h.pow 12
  have h6 : Tendsto (fun r : ℝ => (σ / r)^6) atTop (𝓝 0) := by
    simpa using h.pow 6
  have hsub : Tendsto (fun r : ℝ => (σ / r)^12 - (σ / r)^6) atTop (𝓝 0) := by
    simpa using h12.sub h6
  have h4 : Tendsto (fun r : ℝ => 4 * ε * ((σ / r)^12 - (σ / r)^6)) atTop (𝓝 0) := by
    simpa using hsub.const_mul (4 * ε)
  change Tendsto (fun r : ℝ => 4 * ε * ((σ / r)^12 - (σ / r)^6)) atTop (𝓝 0)
  exact h4

/-- Explicit first derivative `V'(r) = 24ε(σ^6/r^7 - 2σ^12/r^13)` at nonzero
`r`.

非零 `r` 处的一阶导数显式公式
`V'(r) = 24ε(σ^6/r^7 - 2σ^12/r^13)`。 -/
lemma hasDerivAt_V (ε σ r : ℝ) (hr : r ≠ 0) : HasDerivAt (V ε σ) (Vderiv ε σ r) r := by
  have hu' := (hasDerivAt_const (x := r) σ).div (hasDerivAt_id r) hr
  have hu : HasDerivAt (fun y : ℝ => σ / y) (-(σ / r^2)) r := by
    convert hu' using 1
    · ext y; rfl
    · field_simp [hr]; simp; ring
  have h12 : HasDerivAt (fun y : ℝ => (σ / y)^12) (-(12 * (σ / r)^11 * (σ / r^2))) r := by
    convert hu.pow 12 using 1
    ring
  have h6 : HasDerivAt (fun y : ℝ => (σ / y)^6) (-(6 * (σ / r)^5 * (σ / r^2))) r := by
    convert hu.pow 6 using 1
    ring
  have hsub : HasDerivAt (fun y : ℝ => (σ / y)^12 - (σ / y)^6)
      (-(12 * (σ / r)^11 * (σ / r^2)) - (-(6 * (σ / r)^5 * (σ / r^2)))) r := h12.sub h6
  have h4 : HasDerivAt (fun y : ℝ => 4 * ε * ((σ / y)^12 - (σ / y)^6))
      (4 * ε * (-(12 * (σ / r)^11 * (σ / r^2)) - (-(6 * (σ / r)^5 * (σ / r^2))))) r := by
    exact hsub.const_mul (4 * ε)
  unfold V Vderiv
  convert h4 using 1
  field_simp [hr]
  ring

/-- Derivative of `c / r^7`, used to differentiate the first term of `V'`.

`c / r^7` 的导数，用于对 `V'` 的第一项求导。 -/
lemma hasDerivAt_const_div_pow_seven (c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y^7) (-(7 * c / r^8)) r := by
  have hden : HasDerivAt (fun y : ℝ => y^7) ((7:ℝ) * r^(7-1)) r := hasDerivAt_pow 7 r
  have h := (hasDerivAt_const (x := r) c).div hden (pow_ne_zero 7 hr)
  convert h using 1
  field_simp [hr]
  ring

/-- Derivative of `c / r^13`, used to differentiate the second term of `V'`.

`c / r^13` 的导数，用于对 `V'` 的第二项求导。 -/
lemma hasDerivAt_const_div_pow_thirteen (c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y^13) (-(13 * c / r^14)) r := by
  have hden : HasDerivAt (fun y : ℝ => y^13) ((13:ℝ) * r^(13-1)) r := hasDerivAt_pow 13 r
  have h := (hasDerivAt_const (x := r) c).div hden (pow_ne_zero 13 hr)
  convert h using 1
  field_simp [hr]
  ring

/-- Explicit second derivative
`V''(r) = 24ε(26σ^12/r^14 - 7σ^6/r^8)` at nonzero `r`.

非零 `r` 处的二阶导数显式公式
`V''(r) = 24ε(26σ^12/r^14 - 7σ^6/r^8)`。 -/
lemma hasDerivAt_Vderiv (ε σ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (Vderiv ε σ) (Vsecond ε σ r) r := by
  have h1 : HasDerivAt (fun y : ℝ => σ^6 / y^7) (-(7 * σ^6 / r^8)) r :=
    hasDerivAt_const_div_pow_seven (σ^6) hr
  have h2 : HasDerivAt (fun y : ℝ => σ^12 / y^13) (-(13 * σ^12 / r^14)) r :=
    hasDerivAt_const_div_pow_thirteen (σ^12) hr
  have hsub : HasDerivAt (fun y : ℝ => σ^6 / y^7 - 2 * (σ^12 / y^13))
      (-(7 * σ^6 / r^8) - 2 * (-(13 * σ^12 / r^14))) r := by
    exact h1.sub (h2.const_mul 2)
  have h := hsub.const_mul (24 * ε)
  unfold Vderiv Vsecond
  convert h using 1
  field_simp [hr]
  ring

/-- The stationary condition `V'(r) = 0` is equivalent to `r^6 = 2σ^6` for
positive `ε`, `σ`, and `r`.

对正 `ε`、`σ`、`r`，驻点条件 `V'(r) = 0` 等价于 `r^6 = 2σ^6`。 -/
lemma Vderiv_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    Vderiv ε σ r = 0 ↔ r^6 = 2 * σ^6 := by
  have hfac : σ^6 / r^7 - 2 * σ^12 / r^13 = (σ^6 * r^6 - 2 * σ^12) / r^13 := by
    field_simp [hr.ne']
  constructor
  · intro hzero
    have h24 : (24:ℝ) * ε ≠ 0 := by positivity
    have hinner : σ^6 / r^7 - 2 * σ^12 / r^13 = 0 := by
      unfold Vderiv at hzero
      exact (mul_eq_zero.mp hzero).resolve_left h24
    have hnum : σ^6 * r^6 - 2 * σ^12 = 0 := by
      rw [hfac] at hinner
      exact (div_eq_zero_iff.mp hinner).resolve_right (pow_ne_zero 13 hr.ne')
    have hσ6 : σ^6 ≠ 0 := pow_ne_zero 6 hσ.ne'
    have hfactor : σ^6 * (r^6 - 2 * σ^6) = 0 := by
      calc
        σ^6 * (r^6 - 2 * σ^6) = σ^6 * r^6 - 2 * σ^12 := by ring
        _ = 0 := hnum
    have hsub : r^6 - 2 * σ^6 = 0 := (mul_eq_zero.mp hfactor).resolve_left hσ6
    linarith
  · intro h
    unfold Vderiv
    rw [hfac]
    have hnum : σ^6 * r^6 - 2 * σ^12 = 0 := by
      rw [h]
      ring
    rw [hnum]
    simp

/-- For positive `r` and `σ`, the sixth-power equation `r^6 = 2σ^6` has the
unique solution `r = r_m`.

对正 `r`、`σ`，六次幂方程 `r^6 = 2σ^6` 的唯一解是 `r = r_m`。 -/
lemma eq_rm_of_pow_six {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (h : r^6 = 2 * σ^6) :
    r = rm σ := by
  have hrm : 0 < rm σ := rm_pos hσ
  have heq : r^6 = (rm σ)^6 := by
    rw [h, rm_pow_six]
  exact (pow_left_inj₀ hr.le hrm.le (by norm_num : (6:ℕ) ≠ 0)).mp heq

/-- The second derivative of `V` equals `Vsecond` at nonzero `r`.

在非零 `r` 处，`V` 的二阶导数等于 `Vsecond`。 -/
lemma second_deriv_V (ε σ r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (V ε σ)) r = Vsecond ε σ r := by
  have hderiv : deriv (V ε σ) =ᶠ[𝓝 r] Vderiv ε σ := by
    filter_upwards [eventually_ne_nhds (a := r) (b := 0) hr] with y hy
    exact (hasDerivAt_V ε σ y hy).deriv
  have h2 : HasDerivAt (deriv (V ε σ)) (Vsecond ε σ r) r :=
    (hasDerivAt_Vderiv ε σ r hr).congr_of_eventuallyEq hderiv
  exact h2.deriv

/-- At the equilibrium distance the second derivative is positive.

平衡距离处的二阶导数为正。 -/
lemma Vsecond_rm_pos {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    0 < Vsecond ε σ (rm σ) := by
  have hrm : 0 < rm σ := rm_pos hσ
  have h6 := rm_pow_six σ
  have hratio : (σ / rm σ)^6 = 1/2 := by
    rw [div_pow, h6]
    field_simp [hσ.ne']
  have hr2 : (σ / rm σ)^12 = 1/4 := by
    rw [show (σ / rm σ)^12 = ((σ / rm σ)^6)^2 by ring, hratio]
    norm_num
  unfold Vsecond
  have hA : 26 * σ^12 / (rm σ)^14 = 26 * ((σ / rm σ)^12 / (rm σ)^2) := by
    field_simp [hrm.ne']
  have hB : 7 * σ^6 / (rm σ)^8 = 7 * ((σ / rm σ)^6 / (rm σ)^2) := by
    field_simp [hrm.ne']
  rw [hA, hB, hratio, hr2]
  have hval : 26 * ((1:ℝ)/4 / (rm σ)^2) - 7 * ((1:ℝ)/2 / (rm σ)^2) = 3 / (rm σ)^2 := by
    field_simp [hrm.ne']; ring
  rw [hval]
  exact mul_pos (by positivity) (by positivity)

/-- The second derivative at `r_m` is positive: `V''(r_m) > 0`.

在 `r_m` 处二阶导数为正：`V''(r_m) > 0`。 -/
lemma second_deriv_rm_pos {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    0 < deriv (deriv (V ε σ)) (rm σ) := by
  rw [second_deriv_V ε σ (rm σ) (rm_pos hσ).ne']
  exact Vsecond_rm_pos hε hσ

/-- Equivalence of the two common parametrizations:
`V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]` for positive `σ` and `r`.

两种常用参数化的等价性：对正 `σ`、`r`，
`V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]`。 -/
lemma V_rm_form (ε σ r : ℝ) (hσ : 0 < σ) (hr : 0 < r) :
    V ε σ r = ε * ((rm σ / r)^12 - 2 * (rm σ / r)^6) := by
  have h6 : (rm σ / r)^6 = 2 * (σ / r)^6 := by
    rw [div_pow, div_pow, rm_pow_six]
    field_simp [hr.ne']
  have h12 : (rm σ / r)^12 = 4 * (σ / r)^12 := by
    rw [show (rm σ / r)^12 = ((rm σ / r)^6)^2 by ring, h6]
    ring
  unfold V
  rw [h12, h6]
  ring

end LJ
