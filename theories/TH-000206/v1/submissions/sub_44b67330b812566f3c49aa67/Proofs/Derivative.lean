/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — derivative proofs / 导数证明模块.

  【中文】本模块证明缓冲容量的微分结构：
  * `pH` 关于 `h` 的导数 `dpH/dh = -1/(h ln10)`；
  * pH 坐标的逆 `hOfPH p = c° 10^{-p}` 关于 `p` 的导数
    `dh/dpH = -h ln10`；
  * 电荷平衡函数 `b(h) = C_a K_a/(K_a+h) + K_w/h - h` 关于 `h` 的导数
    `db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`；
  * 链式法则给出 `db/dpH = β`，其中
    `β = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`。

  这些结果在 `h = hOfPH p > 0`、`K_a > 0`、`C_a > 0`、`K_w > 0`
  下成立；没有使用数值近似或离散差分。

  【English】This module proves the differential structure of buffer
  capacity:
  * the derivative of `pH` with respect to `h`,
    `dpH/dh = -1/(h ln10)`;
  * the derivative of the inverse pH coordinate `hOfPH p = c° 10^{-p}`
    with respect to `p`, `dh/dpH = -h ln10`;
  * the derivative of the charge-balance function
    `b(h) = C_a K_a/(K_a+h) + K_w/h - h` with respect to `h`,
    `db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`;
  * the chain rule gives `db/dpH = β`, where
    `β = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`.

  These results hold for `h = hOfPH p > 0`, `K_a > 0`, `C_a > 0`, and
  `K_w > 0`; no numerical approximation or finite difference is used.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BUFFER

noncomputable section

/-- 【中文】对任意实数 `p`，`hOfPH p` 严格为正。

[English] For every real `p`, `hOfPH p` is strictly positive. -/
theorem hOfPH_pos (p : ℝ) : 0 < hOfPH p := by
  unfold hOfPH
  exact mul_pos standardConcentration_pos (Real.exp_pos _)

/-- 【中文】`hOfPH p` 非零。

[English] `hOfPH p` is nonzero. -/
theorem hOfPH_ne_zero (p : ℝ) : hOfPH p ≠ 0 :=
  ne_of_gt (hOfPH_pos p)

/-- 【中文】`pH` 与 `hOfPH` 互为逆：`pH (hOfPH p) = p`。

[English] `pH` and `hOfPH` are mutually inverse: `pH (hOfPH p) = p`. -/
theorem pH_hOfPH (p : ℝ) : pH (hOfPH p) = p := by
  unfold pH hOfPH
  have hc0 : standardConcentration ≠ 0 := standardConcentration_ne_zero
  have hL : logTen ≠ 0 := logTen_ne_zero
  field_simp [hc0, hL]
  rw [Real.log_exp]
  ring

/-- 【中文】在正浓度 `h > 0` 上，`hOfPH (pH h) = h`。

[English] On positive concentrations `h > 0`, `hOfPH (pH h) = h`. -/
theorem hOfPH_pH {h : ℝ} (hh : 0 < h) : hOfPH (pH h) = h := by
  unfold pH hOfPH
  have hc0 : standardConcentration ≠ 0 := standardConcentration_ne_zero
  have hL : logTen ≠ 0 := logTen_ne_zero
  have hratio : 0 < h / standardConcentration :=
    div_pos hh standardConcentration_pos
  field_simp [hc0, hL]
  rw [Real.exp_log hratio]
  field_simp [hc0]

/-- 【中文】`pH` 关于 `h` 的导数：
`dpH/dh = -1/(h ln10)`（`h ≠ 0`）。

[English] Derivative of `pH` with respect to `h`:
`dpH/dh = -1/(h ln10)` (for `h ≠ 0`). -/
theorem pH_hasDerivAt (h : ℝ) (hh : h ≠ 0) :
    HasDerivAt pH (-1 / (h * logTen)) h := by
  unfold pH
  have hc0 : standardConcentration ≠ 0 := standardConcentration_ne_zero
  have hinner_ne : h / standardConcentration ≠ 0 :=
    div_ne_zero hh hc0
  have hinner : HasDerivAt (fun x : ℝ => x / standardConcentration)
      (1 / standardConcentration) h := by
    simpa using (hasDerivAt_id h).div_const standardConcentration
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / standardConcentration))
      ((h / standardConcentration)⁻¹ * (1 / standardConcentration)) h := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log hinner_ne).comp h hinner
  have hneg : HasDerivAt (fun x : ℝ => -Real.log (x / standardConcentration))
      (-((h / standardConcentration)⁻¹ * (1 / standardConcentration))) h :=
    hlog.neg
  have hdiv : HasDerivAt
      (fun x : ℝ => -Real.log (x / standardConcentration) / logTen)
      (-((h / standardConcentration)⁻¹ * (1 / standardConcentration)) / logTen) h :=
    hneg.div_const logTen
  convert hdiv using 1
  field_simp [hc0, logTen_ne_zero]

/-- 【中文】`pH` 的导数写成显式 `deriv` 形式。

[English] The derivative of `pH` written with `deriv`. -/
theorem deriv_pH (h : ℝ) (hh : h ≠ 0) :
    deriv pH h = -1 / (h * logTen) :=
  (pH_hasDerivAt h hh).deriv

/-- 【中文】`hOfPH` 关于 `p` 的导数：
`dh/dpH = -ln10 · h`。

[English] Derivative of `hOfPH` with respect to `p`:
`dh/dpH = -ln10 · h`. -/
theorem hOfPH_hasDerivAt (p : ℝ) :
    HasDerivAt hOfPH (-logTen * hOfPH p) p := by
  unfold hOfPH
  have hinner : HasDerivAt (fun q : ℝ => -logTen * q) (-logTen) p := by
    simpa using (hasDerivAt_id p).const_mul (-logTen)
  have hexp : HasDerivAt (fun q : ℝ => Real.exp (-logTen * q))
      (Real.exp (-logTen * p) * (-logTen)) p :=
    (Real.hasDerivAt_exp (-logTen * p)).comp p hinner
  have hc : HasDerivAt
      (fun q : ℝ => standardConcentration * Real.exp (-logTen * q))
      (standardConcentration * (Real.exp (-logTen * p) * (-logTen))) p :=
    hexp.const_mul standardConcentration
  convert hc using 1
  ring

/-- 【中文】`hOfPH` 的导数写成显式 `deriv` 形式。

[English] The derivative of `hOfPH` written with `deriv`. -/
theorem deriv_hOfPH (p : ℝ) :
    deriv hOfPH p = -logTen * hOfPH p :=
  (hOfPH_hasDerivAt p).deriv

/-- 【中文】电荷平衡函数关于 `h` 的导数：
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`。

[English] Derivative of the charge-balance function with respect to `h`:
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`. -/
theorem strongBaseConc_hasDerivAt (Ca Ka Kw h : ℝ)
    (hh : h ≠ 0) (hden : Ka + h ≠ 0) :
    HasDerivAt (fun x : ℝ => strongBaseConc Ca Ka Kw x)
      (-(Ca * Ka / (Ka + h) ^ 2) - Kw / h ^ 2 - 1) h := by
  unfold strongBaseConc anionConc hydroxideConc
  have h1 : HasDerivAt (fun x : ℝ => Ka + x) 1 h := by
    simpa using (hasDerivAt_id h).const_add Ka
  have h2 : HasDerivAt (fun x : ℝ => Ca * Ka / (Ka + x))
      ((0 * (Ka + h) - Ca * Ka * 1) / (Ka + h) ^ 2) h :=
    (hasDerivAt_const (x := h) (c := Ca * Ka)).div h1 hden
  have h3 : HasDerivAt (fun x : ℝ => Kw / x)
      ((0 * h - Kw * 1) / h ^ 2) h :=
    (hasDerivAt_const (x := h) (c := Kw)).div (hasDerivAt_id h) hh
  have h4 : HasDerivAt (fun x : ℝ => Ca * Ka / (Ka + x) + Kw / x - x)
      (((0 * (Ka + h) - Ca * Ka * 1) / (Ka + h) ^ 2) +
        ((0 * h - Kw * 1) / h ^ 2) - 1) h :=
    (h2.add h3).sub (hasDerivAt_id h)
  convert h4 using 1
  field_simp [hden, hh]
  ring

/-- 【中文】电荷平衡函数的 `deriv` 形式。

[English] The `deriv` form of the charge-balance derivative. -/
theorem deriv_strongBaseConc (Ca Ka Kw h : ℝ)
    (hh : h ≠ 0) (hden : Ka + h ≠ 0) :
    deriv (fun x : ℝ => strongBaseConc Ca Ka Kw x) h =
      -(Ca * Ka / (Ka + h) ^ 2) - Kw / h ^ 2 - 1 :=
  (strongBaseConc_hasDerivAt Ca Ka Kw h hh hden).deriv

/-- 【中文】**缓冲指数作为 `db/dpH`。**
设 `C_a, K_a, K_w > 0`，令 `h = hOfPH p > 0`。则电荷平衡函数
`p ↦ b(h(p))` 在 `p` 处的导数为
`β = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`。

证明使用链式法则：
`db/dpH = (db/dh)(dh/dpH)`，其中
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`，
`dh/dpH = -h ln10`，再代数化简。

[English] **The buffer index as `db/dpH`.**
Let `C_a, K_a, K_w > 0` and `h = hOfPH p > 0`. Then the derivative of
the charge-balance function `p ↦ b(h(p))` at `p` is
`β = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`.

The proof uses the chain rule:
`db/dpH = (db/dh)(dh/dpH)`, with
`db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1` and
`dh/dpH = -h ln10`, followed by algebraic simplification. -/
theorem bufferIndex_eq_deriv_aux (Ca Ka Kw : ℝ) (p : ℝ)
    (_hCa : 0 < Ca) (hKa : 0 < Ka) (_hKw : 0 < Kw) :
    deriv (fun q : ℝ => strongBaseConc Ca Ka Kw (hOfPH q)) p =
      bufferIndex Ca Ka Kw (hOfPH p) := by
  have hp : 0 < hOfPH p := hOfPH_pos p
  have hp_ne : hOfPH p ≠ 0 := ne_of_gt hp
  have hden : Ka + hOfPH p ≠ 0 := by positivity
  have hb := strongBaseConc_hasDerivAt Ca Ka Kw (hOfPH p) hp_ne hden
  have hh := hOfPH_hasDerivAt p
  have hcomp : HasDerivAt
      (fun q : ℝ => strongBaseConc Ca Ka Kw (hOfPH q))
      ((-(Ca * Ka / (Ka + hOfPH p) ^ 2) - Kw / (hOfPH p) ^ 2 - 1) *
        (-logTen * hOfPH p)) p :=
    hb.comp p hh
  rw [hcomp.deriv]
  unfold bufferIndex acidTerm waterTerm
  field_simp [hden, hp_ne]
  ring

end

end BUFFER
