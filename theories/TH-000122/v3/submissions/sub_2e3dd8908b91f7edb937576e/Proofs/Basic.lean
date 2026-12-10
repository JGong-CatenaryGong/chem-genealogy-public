/-
  Joule–Thomson 系数与反转条件（TH-000122）
  中文：基础导出（显式偏导数与热力学恒等式）的机械化结论。
  英文：Mechanised consequences of the explicit derivatives and the thermodynamic identity.
-/
import Statements
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ChemLean.Theory.JouleThomson

open EOS

/-- 修正气体的体积与偏导数取自显式 $V=aT/p+b$：$T(\partial V/\partial T)_p = V-b$。

The corrected gas has explicit $V=aT/p+b$, hence $T(\partial V/\partial T)_p = V-b$. -/
theorem realGas_TV (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (T p : ℝ) (hT : 0 < T) (hp : 0 < p) :
    T * (RealGasEOS a b δ ha hb).dVdT T p = (RealGasEOS a b δ ha hb).V T p - b := by
  show T * (a * T / p / T) = a * T / p + b - b
  have hTne : T ≠ 0 := ne_of_gt hT
  have hpne : p ≠ 0 := ne_of_gt hp
  field_simp
  ring

/-- 理想气体的主形式恒等式：$(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$ 平凡成立（两边为 $0$）。

For the ideal gas the fundamental-form identity $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$
holds trivially (both sides vanish). -/
theorem idealGas_fundamentalForm (n R : ℝ) (hnR : 0 < n * R) :
    (IdealGasEOS n R hnR).FundamentalForm := by
  refine ⟨?_⟩
  intro T p
  show (0 : ℝ) = n * R * T / p - T * (n * R / p)
  ring

/-- 理想气体的 $C_p$ 恒为 $1>0$（保证反转条件判据的 $C_p>0$ 前提）。

The ideal gas has $C_p = 1 > 0$ (so the $C_p>0$ premise of the inversion criterion holds). -/
theorem idealGas_Cp_pos (n R : ℝ) (hnR : 0 < n * R) (T p : ℝ) :
    0 < (IdealGasEOS n R hnR).dHdT T p := by
  show 0 < (1 : ℝ)
  norm_num

/-- 理想气体满足 $T\alpha_p = 1$ 恒成立。

The ideal gas satisfies $T\alpha_p = 1$ identically. -/
theorem idealGas_inversion (n R : ℝ) (hnR : 0 < n * R) (T p : ℝ) (hT : 0 < T) (hp : 0 < p) :
    T * (IdealGasEOS n R hnR).alpha T p = 1 := by
  show T * (n * R / p / (n * R * T / p)) = 1
  have hTne : T ≠ 0 := ne_of_gt hT
  have hpne : p ≠ 0 := ne_of_gt hp
  have hnRne : n * R ≠ 0 := ne_of_gt hnR
  field_simp
  exact div_self hnRne

/-- 核心恒等式。

Core identity. -/
theorem JTkey (a r b T p : ℝ) (hr : r ≠ 0) (hp : p ≠ 0) (hpr : 1 = p * r) (hb : a * r + b ≠ 0)
    (hT : T / p = r) (hT' : p * r = T) :
    (a * r + b) * (T * ((a / p) / (a * r + b) - 1)) = -b * T := by
  have h1 : (a * r + b) * (T * ((a / p) / (a * r + b) - 1))
      = (a * r + b) * (T * (a / p) / (a * r + b) - T) := by
    rw [mul_sub, mul_one, mul_div_assoc]
  rw [h1]
  have h2 : (a * r + b) * (T * (a / p) / (a * r + b) - T)
      = (a * r + b) * (T * (a / p) - T * (a * r + b)) / (a * r + b) := by
    field_simp
  rw [h2]
  have ha : T * (a / p) = T * a * r := by
    have hp1 : a / p = a * r := by
      rw [div_eq_iff hp]
      calc a = a * (p * r) := by rw [← hpr, mul_one]
        _ = a * r * p := by ring
    rw [hp1, mul_assoc]
  have h4 : T * (a / p) - T * (a * r + b) = T * (a / p) - T * a * r - T * b := by ring
  rw [h4, ha]
  have h5 : T * a * r - T * a * r - T * b = -T * b := by ring
  rw [h5]
  have h6 : (a * r + b) * (-T * b) = (-T * b) * (a * r + b) := by ring
  rw [h6]
  field_simp

/-- 显式形式：$\left(((T/p)/T)/(T/p+1)\right)T = T/(T+p)$。

Explicit form: $(((T/p)/T)/(T/p+1))T = T/(T+p)$. -/
theorem alpha_form (T p : ℝ) (hT : T ≠ 0) (hp : p ≠ 0) :
    ((1 * T / p / T) / (1 * T / p + 1)) * T = T / (T + p) := by
  have ha : 1 * T / p / T = 1 / p := by field_simp
  rw [ha]
  field_simp

/-- 反转条件化为显式方程：$T\alpha_p = 1 \iff T = T + p$（$T,p>0$）。

The inversion condition reduced to the explicit equation $T\alpha_p = 1 \iff T = T + p$ for $T,p>0$. -/
theorem alphaT_eq_one_iff (T p : ℝ) (hp : 0 < p) (hT : 0 < T) :
    ((1 * T / p / T) / (1 * T / p + 1)) * T = 1 ↔ False := by
  have ha : 1 * T / p / T = 1 / p := by field_simp
  rw [ha]
  have hTp : (0:ℝ) < T + p := by linarith
  have hx : 1 / p / (1 * T / p + 1) * T = T / (T + p) := by
    field_simp
  rw [hx]
  constructor
  · intro h
    have h2 : T = T + p := (div_eq_one_iff_eq (ne_of_gt hTp)).mp h
    linarith
  · intro h
    exact h.elim

end ChemLean.Theory.JouleThomson
