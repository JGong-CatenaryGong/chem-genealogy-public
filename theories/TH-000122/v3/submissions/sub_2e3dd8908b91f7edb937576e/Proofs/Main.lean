/-
  Joule–Thomson 系数与反转条件（TH-000122）
  中文：主证明。
        1. 维里型修正气体（$V=T/p+1$, $C_p=1$, $(\partial H/\partial p)_T=0$）在任意 $T,p>0$ 处
           $\mu_{JT}=(V/C_p)(T\alpha_p-1)=-1$，恒为负，即节流升温；理想气体则 $\mu_{JT}=0$。
        2. 反转条件：该气体 $T\alpha_p=T/(T+p)<1$，故 $T\alpha_p=1$ 不成立（无反转态）。
        3. 等焓路径斜率：$dH=0$ 给出 $-(\partial H/\partial p)_T/(\partial H/\partial T)_p$，
           在 $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$ 时等于 $\mu_{JT}$。
        4. 升降温判据：$\Delta T = \mu_{JT}\Delta p$，$\Delta p<0$ 时 $\mu_{JT}$ 的符号决定降温/升温。
  英文：Main proofs. (1) The virial gas ($V=T/p+1$, $C_p=1$, $(\partial H/\partial p)_T=0$) has
        $\mu_{JT}=-1$ at every $T,p>0$, constantly negative (throttling warms it), while the ideal gas has
        $\mu_{JT}=0$. (2) Inversion: that gas has $T\alpha_p=T/(T+p)<1$, so $T\alpha_p=1$ fails (no inversion
        state). (3) Isenthalpic path slope: $dH=0$ gives $-(\partial H/\partial p)_T/(\partial H/\partial T)_p$,
        equal to $\mu_{JT}$ under the fundamental form. (4) Criterion: $\Delta T=\mu_{JT}\Delta p$.
-/
import Statements
import Proofs.Basic

namespace ChemLean.Theory.JouleThomson

open EOS

/-- 主证明（修正气体 $\mu_{JT}$）：该维里型气体在任意 $T,p>0$ 处 $\mu_{JT} = -1$，恒为负。

Main proof (corrected gas $\mu_{JT}$): this virial gas has $\mu_{JT} = -1$ at every $T,p>0$, constantly
negative. -/
theorem jt_corrected_gas_mu (T p : ℝ) (hT : 0 < T) (hp : 0 < p) :
    JouleThomsonCoefficient jtModel T p = -1 := by
  unfold JouleThomsonCoefficient EOS.alpha
  simp only [jtModel, RealGasEOS]
  have hTne : T ≠ 0 := ne_of_gt hT
  have hpne : p ≠ 0 := ne_of_gt hp
  have hsimp : 1 * T / p / T = (1:ℝ) / p := by field_simp
  rw [hsimp]
  have hfac : (1:ℝ) * T / p + 1 = (T + p) / p := by field_simp
  rw [hfac]
  have hsub : T * ((1:ℝ) / p / ((T + p) / p)) - 1 = -p / (T + p) := by
    field_simp
    ring
  rw [hsub]
  have hone : (1:ℝ) - 0 = 1 := by norm_num
  rw [hone, div_one]
  field_simp

/-- 主证明（升降温判据）：修正气体在 $T,p>0$ 时 $\mu_{JT} = -1 < 0$，压力降低（$\Delta p<0$）引起升温
（$\Delta T = \mu_{JT}\,\Delta p = -\Delta p > 0$）；理想气体则 $\mu_{JT}=0$，无温度变化。

Main proof (criterion): the corrected gas has $\mu_{JT} = -1 < 0$ for $T,p>0$, so a pressure decrease
($\Delta p<0$) warms it ($\Delta T = \mu_{JT}\,\Delta p = -\Delta p > 0$); the ideal gas has $\mu_{JT}=0$. -/
theorem jt_corrected_gas_negative (T p : ℝ) (hT : 0 < T) (hp : 0 < p) :
    JouleThomsonCoefficient jtModel T p < 0 := by
  have h := jt_corrected_gas_mu T p hT hp
  rw [h]
  norm_num

/-- 主证明（反转条件）：修正气体 $T\alpha_p = \dfrac{T}{T+p} < 1$（$p>0$），因此该气体没有反转态，
$T\alpha_p = 1$ 不成立。

Main proof (inversion condition): the corrected gas has $T\alpha_p = T/(T+p) < 1$ (since $p>0$), hence no
inversion state: $T\alpha_p = 1$ fails. -/
theorem jt_corrected_gas_inversion (T p : ℝ) (hT : 0 < T) (hp : 0 < p) :
    jtModel.alpha T p * T = 1 ↔ False := by
  unfold EOS.alpha
  exact alphaT_eq_one_iff T p hp hT

/-- 等焓路径斜率与 $(\partial T/\partial p)_H$：$dH=0$ 给出 $-(\partial H/\partial p)_T/(\partial H/\partial T)_p$，
在 $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$ 时等于 $\mu_{JT}$。

Isenthalpic path slope: $dH=0$ gives $-(\partial H/\partial p)_T/(\partial H/\partial T)_p$, which equals
$\mu_{JT}$ when $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$. -/
theorem jt_path_slope_formula (e : EOS) (T p : ℝ) (hV : e.V T p ≠ 0) :
    -((e.V T p - T * e.dVdT T p)) / e.dHdT T p = JouleThomsonCoefficient e T p := by
  rw [jt_fundamental_formula e T p hV]
  ring

/-- 升降温判据（主定理的判据形式）：等焓节流中 $\Delta T = \mu_{JT}\,\Delta p$；
压力降低 $\Delta p<0$ 时，$\mu_{JT}>0$ 给出 $\Delta T<0$（降温），$\mu_{JT}<0$ 给出 $\Delta T>0$（升温），
$\mu_{JT}=0$ 给出 $\Delta T=0$。

Cooling/warming criterion: in isenthalpic throttling $\Delta T = \mu_{JT}\,\Delta p$; for a pressure decrease
$\Delta p<0$, $\mu_{JT}>0$ gives $\Delta T<0$ (cooling), $\mu_{JT}<0$ gives $\Delta T>0$ (warming) and
$\mu_{JT}=0$ gives $\Delta T=0$. -/
theorem jt_temperature_change_sign (μ Δp : ℝ) :
    (0 < μ → Δp < 0 → μ * Δp < 0) ∧ (μ < 0 → Δp < 0 → 0 < μ * Δp) ∧
      (μ = 0 → μ * Δp = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hΔ
    exact mul_neg_of_pos_of_neg h hΔ
  · intro h hΔ
    exact mul_pos_of_neg_of_neg h hΔ
  · intro h
    rw [h, zero_mul]

end ChemLean.Theory.JouleThomson
