/-
  Joule–Thomson 系数与反转条件（TH-000122）
  中文：陈述层。逐条对应理论卡的断言（仅作陈述，证明在 `Statements` 的证明体与 `Proofs/`）。
  英文：Statement layer, one statement per assertion of the theory card (proved in place; extra main
        results in `Proofs/`).
-/
import Definitions

namespace ChemLean.Theory.JouleThomson

open EOS

/-- 卡片：由 $dH = T\,dS + V\,dp$ 得
$\mu_{JT} = [T(\partial V/\partial T)_{p,n} - V]/C_p$
(其中 $(\partial H/\partial p)_T$ 的显式值由 $dH=T\,dS+V\,dp$ 与 $S=-(\partial A/\partial T)_V$ 给出)。

Card: from $dH = T\,dS + V\,dp$,
$\mu_{JT} = [T(\partial V/\partial T)_{p,n} - V]/C_p$
(the explicit value of $(\partial H/\partial p)_T$ follows from $dH=T\,dS+V\,dp$ and $S=-(\partial A/\partial T)_V$). -/
theorem jt_fundamental_formula (e : EOS) (T p : ℝ) (hV : e.V T p ≠ 0) :
    JouleThomsonCoefficient e T p
      = (T * e.dVdT T p - e.V T p) / e.dHdT T p := by
  rw [JouleThomsonCoefficient, EOS.alpha]
  field_simp

/-- 卡片：$\mu_{JT} = (V/C_p)(T\alpha_p - 1)$（`JouleThomsonCoefficient` 的定义形式，
  与其 $[T(\partial V/\partial T)_p-V]/C_p$ 形式一致）。

Card: $\mu_{JT} = (V/C_p)(T\alpha_p - 1)$ (the defining form of `JouleThomsonCoefficient`, consistent with
the bracketed form $[T(\partial V/\partial T)_p-V]/C_p$). -/
theorem jt_expansion_formula (e : EOS) (T p : ℝ) :
    JouleThomsonCoefficient e T p
      = (e.V T p / e.dHdT T p) * (T * e.alpha T p - 1) := by
  rfl

/-- 卡片：沿稳态等焓节流路径 $p \mapsto T(p)$，$(\partial T/\partial p)_H$（路径斜率）等于 $\mu_{JT}$
（$C_p\neq0$ 且 $(\partial H/\partial p)_T$ 取主形式值时；后者由 $dH=0$ 与 `FundamentalForm` 给出）。

Card: along a steady isenthalpic path $p\mapsto T(p)$, the path slope $(\partial T/\partial p)_H$ equals
$\mu_{JT}$ (for $C_p\neq0$ and the fundamental-form value of $(\partial H/\partial p)_T$, implied by $dH=0$
together with `FundamentalForm`). -/
theorem jt_isenthalpic_path (e : EOS) (P : ThrottlingPath e) (hFF : e.FundamentalForm)
    (hV : e.V (P.Tof P.p₀) P.p₀ ≠ 0) :
    -(e.dHdp (P.Tof P.p₀) P.p₀) / e.dHdT (P.Tof P.p₀) P.p₀
      = JouleThomsonCoefficient e (P.Tof P.p₀) P.p₀ := by
  rw [hFF.eq (P.Tof P.p₀) P.p₀, jt_fundamental_formula e (P.Tof P.p₀) P.p₀ hV]
  ring

/-- 卡片：反转轨迹满足 $T\alpha_p = 1$（$V>0$、$C_p>0$ 时为充要条件）。

Card: the inversion locus satisfies $T\alpha_p = 1$ (necessary and sufficient when $V>0$, $C_p>0$). -/
theorem jt_inversion (e : EOS) (T p : ℝ) (hV : 0 < e.V T p) (hCp : 0 < e.dHdT T p) :
    JouleThomsonCoefficient e T p = 0 ↔ T * e.alpha T p = 1 := by
  unfold JouleThomsonCoefficient
  constructor
  · intro h
    have hVne : e.V T p ≠ 0 := ne_of_gt hV
    have hCpne : e.dHdT T p ≠ 0 := ne_of_gt hCp
    have h2 : T * e.alpha T p - 1 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd (div_eq_zero_iff.mp h1) (by tauto)
      · exact h1
    linarith
  · intro h
    have h2 : T * e.alpha T p - 1 = 0 := by linarith
    rw [h2, mul_zero]

/-- 卡片（符号部分）：$V>0$、$C_p>0$ 时，$\mu_{JT}>0$ 推出 $T\alpha_p>1$，$\mu_{JT}<0$ 推出 $T\alpha_p<1$。

Card (sign part): for $V>0$, $C_p>0$, $\mu_{JT}>0$ implies $T\alpha_p>1$ and $\mu_{JT}<0$ implies
$T\alpha_p<1$. -/
theorem jt_cooling_warming_alpha (e : EOS) (T p : ℝ) (hV : 0 < e.V T p) (hCp : 0 < e.dHdT T p) :
    (0 < JouleThomsonCoefficient e T p → 1 < T * e.alpha T p) ∧
      (JouleThomsonCoefficient e T p < 0 → T * e.alpha T p < 1) := by
  have hpos : 0 < e.V T p / e.dHdT T p := div_pos hV hCp
  constructor
  · intro h
    have hmul : 0 < (e.V T p / e.dHdT T p) * (T * e.alpha T p - 1) := h
    have : 0 < T * e.alpha T p - 1 := pos_of_mul_pos_right hmul (le_of_lt hpos)
    linarith
  · intro h
    have hmul : (e.V T p / e.dHdT T p) * (T * e.alpha T p - 1) < 0 := h
    have : T * e.alpha T p - 1 < 0 := neg_of_mul_neg_right hmul (le_of_lt hpos)
    linarith

/-- 卡片：理想气体 $V=nRT/p$ 满足 $T(\partial V/\partial T)_p = V$。

Card: the ideal gas $V=nRT/p$ satisfies $T(\partial V/\partial T)_p = V$. -/
theorem jt_ideal_gas_volume (n R : ℝ) (hnR : 0 < n * R) (T p : ℝ) :
    T * (IdealGasEOS n R hnR).dVdT T p = (IdealGasEOS n R hnR).V T p := by
  show T * (n * R / p) = n * R * T / p
  ring

/-- 卡片：理想气体 $\mu_{JT}=0$ 恒成立。

Card: the ideal gas has $\mu_{JT}=0$ identically. -/
theorem jt_ideal_gas (n R : ℝ) (hnR : 0 < n * R) (T p : ℝ) (hT : 0 < T) (hp : 0 < p) :
    JouleThomsonCoefficient (IdealGasEOS n R hnR) T p = 0 := by
  have hα : T * (IdealGasEOS n R hnR).alpha T p = 1 := by
    show T * (n * R / p / (n * R * T / p)) = 1
    have hTne : T ≠ 0 := ne_of_gt hT
    have hpne : p ≠ 0 := ne_of_gt hp
    have hnRne : n * R ≠ 0 := ne_of_gt hnR
    field_simp
    exact div_self hnRne
  show (IdealGasEOS n R hnR).V T p / (IdealGasEOS n R hnR).dHdT T p *
      (T * (IdealGasEOS n R hnR).alpha T p - 1) = 0
  rw [hα, sub_self, mul_zero]

end ChemLean.Theory.JouleThomson
