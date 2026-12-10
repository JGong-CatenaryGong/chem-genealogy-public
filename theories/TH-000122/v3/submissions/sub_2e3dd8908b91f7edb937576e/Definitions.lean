/-
  ChemLean theory TH-000122: Joule–Thomson coefficient and inversion condition
  中文：定义层。把卡片中的状态方程表述显式化为 `EOS`（含显式偏导数与偏导数自洽性）、
        等焓路径 `ThrottlingPath`、Joule–Thomson 系数 `JouleThomsonCoefficient`，
        以及两个显式状态方程实例 `IdealGasEOS`、`RealGasEOS`。
        与卡片的差异：$(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$（由 $dH = T\,dS + V\,dp$
        与 $S = -(\partial A/\partial T)_V$ 导出）作为 `EOS.FundamentalForm` 显式传递，见 report 的 premise_gaps。
  英文：Definition layer. The card's equation-of-state formulation is made explicit: `EOS` (with explicit
        partial derivatives and their self-consistency), the isenthalpic path `ThrottlingPath`, the
        Joule–Thomson coefficient `JouleThomsonCoefficient`, and two explicit instances `IdealGasEOS`
        and `RealGasEOS`. The thermodynamic identity
        $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$ (from $dH = T\,dS+V\,dp$ and
        $S=-(\partial A/\partial T)_V$) is passed explicitly as `EOS.FundamentalForm`; see premise_gaps.
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ChemLean.Theory.JouleThomson

/-- 线性温度依赖 $A t/p+B$ 对 $t$ 的导数（内部引理）。

Derivative in $t$ of the linear-in-temperature expression $A t/p+B$ (internal lemma). -/
theorem hasDerivAt_affine_T (A B p T : ℝ) :
    HasDerivAt (fun t => A * t / p + B) (A / p) T := by
  have h1 : HasDerivAt (fun t : ℝ => t * A) A T := hasDerivAt_mul_const A
  have h2 : HasDerivAt (fun t : ℝ => t * A / p) (A / p) T := HasDerivAt.div_const h1 p
  have h3 : HasDerivAt (fun t : ℝ => B + t * A / p) (A / p) T := h2.const_add B
  convert h3 using 1
  ext t
  ring

/-- $A T/q + B$ 对 $q$ 的导数（内部引理）。

Derivative in $q$ of $A T/q+B$ (internal lemma). -/
theorem hasDerivAt_inv_T (A B p T : ℝ) (hp : p ≠ 0) :
    HasDerivAt (fun q => A * T / q + B) (-(A * T / p ^ 2)) p := by
  have h0 : HasDerivAt (fun q : ℝ => q⁻¹) (-(p ^ 2)⁻¹) p := hasDerivAt_inv hp
  have h1 : HasDerivAt (fun q : ℝ => A * T * q⁻¹) (A * T * (-(p ^ 2)⁻¹)) p :=
    HasDerivAt.const_mul (A * T) h0
  have h2 : HasDerivAt (fun q : ℝ => B + A * T * q⁻¹) (A * T * (-(p ^ 2)⁻¹)) p :=
    h1.const_add B
  convert h2 using 1
  · ext q; rw [div_eq_mul_inv]; ring
  · rw [div_eq_mul_inv]
    ring

/-- 固定组成单相流体的显式状态方程数据。

中文：`V` 是比容（或摩尔体积），`dVdT`、`dVdp` 是显式偏导数 $(\partial V/\partial T)_p$、$(\partial V/\partial p)_T$，
`H` 是比焓，`dHdp` 是等温焓压偏导 $(\partial H/\partial p)_T$，`dHdT` 是定压热容 $C_p=(\partial H/\partial T)_p$；
`V_pos_at_p`：压力 $p>0$ 时 $V>0$；`dVdT_eq`、`dVdp_eq`、`dHdT_eq`、`dHdp_eq`：显式偏导确为对应函数
对对应变量的导数（状态方程自洽性）。

英文：`V` is the specific (molar) volume, `dVdT` and `dVdp` the explicit partial derivatives
$(\partial V/\partial T)_p$, $(\partial V/\partial p)_T$; `H` is the enthalpy, `dHdp` the isothermal
enthalpy–pressure derivative $(\partial H/\partial p)_T$, and `dHdT` is $C_p=(\partial H/\partial T)_p$.
`V_pos_at_p`: positive volume at positive pressure. `dVdT_eq`, `dVdp_eq`, `dHdT_eq`, `dHdp_eq`: the explicit
derivatives really are derivatives of the corresponding functions (self-consistency of the equation of state). -/
structure EOS where
  /-- 比容 / specific (molar) volume -/
  V : ℝ → ℝ → ℝ
  /-- $(\partial V/\partial T)_p$ -/
  dVdT : ℝ → ℝ → ℝ
  /-- $(\partial V/\partial p)_T$ -/
  dVdp : ℝ → ℝ → ℝ
  /-- 比焓 / specific (molar) enthalpy -/
  H : ℝ → ℝ → ℝ
  /-- $(\partial H/\partial p)_T$ -/
  dHdp : ℝ → ℝ → ℝ
  /-- $C_p = (\partial H/\partial T)_p$ -/
  dHdT : ℝ → ℝ → ℝ
  /-- 正压时体积为正 / positive volume at positive pressure -/
  V_pos_at_p : ∀ T p, 0 < T → 0 < p → 0 < V T p
  /-- $(\partial V/\partial T)_p$ 自洽 / self-consistency of $(\partial V/\partial T)_p$ -/
  dVdT_eq : ∀ T p, 0 < T → HasDerivAt (fun t => V t p) (dVdT T p) T
  /-- $(\partial V/\partial p)_T$ 自洽 / self-consistency of $(\partial V/\partial p)_T$ -/
  dVdp_eq : ∀ T p, 0 < p → HasDerivAt (fun q => V T q) (dVdp T p) p
  /-- $C_p$ 自洽 / self-consistency of $C_p=(\partial H/\partial T)_p$ -/
  dHdT_eq : ∀ T p, 0 < p → HasDerivAt (fun t => H t p) (dHdT T p) T
  /-- $(\partial H/\partial p)_T$ 自洽 / self-consistency of $(\partial H/\partial p)_T$ -/
  dHdp_eq : ∀ T p, 0 < p → HasDerivAt (fun q => H T q) (dHdp T p) p

namespace EOS

/-- 等压膨胀系数 $\alpha_p = V^{-1}(\partial V/\partial T)_{p,n}$。

Isobaric expansion coefficient $\alpha_p = V^{-1}(\partial V/\partial T)_{p,n}$. -/
noncomputable def alpha (e : EOS) (T p : ℝ) : ℝ := e.dVdT T p / e.V T p

/-- 热力学恒等式 $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$（由 $dH=T\,dS+V\,dp$
与 $S=-(\partial A/\partial T)_V$ 导出），以结构命题显式携带。

The thermodynamic identity $(\partial H/\partial p)_T = V - T(\partial V/\partial T)_p$ (from
$dH=T\,dS+V\,dp$ and $S=-(\partial A/\partial T)_V$), carried explicitly as a structure proposition. -/
structure FundamentalForm (e : EOS) : Prop where
  /-- 恒等式本身 / the identity itself -/
  eq : ∀ T p, e.dHdp T p = e.V T p - T * e.dVdT T p

end EOS

/-- Joule–Thomson 系数 $\mu_{JT} = (V/C_p)(T\alpha_p - 1)$。

Joule–Thomson coefficient $\mu_{JT} = (V/C_p)(T\alpha_p - 1)$. -/
noncomputable def JouleThomsonCoefficient (e : EOS) (T p : ℝ) : ℝ :=
  (e.V T p / e.dHdT T p) * (T * e.alpha T p - 1)

/-- 稳态等焓节流路径：$p \mapsto T(p)$ 满足 $H(T(p),p)=h_0$，在工作点 $p_0>0$ 处 $C_p\neq0$。

Steady isenthalpic throttling path: $p\mapsto T(p)$ with $H(T(p),p)=h_0$, and $C_p\neq0$ at $p_0>0$. -/
structure ThrottlingPath (e : EOS) where
  /-- 温度关于压力的路径 / temperature as a function of pressure -/
  Tof : ℝ → ℝ
  /-- 等焓常数值 / constant enthalpy value -/
  h0 : ℝ
  /-- 等焓条件 $H(T(p),p)=h_0$ / isenthalpic condition -/
  isenthalpic : ∀ p, e.H (Tof p) p = h0
  /-- 工作点压力 / operating-point pressure -/
  p₀ : ℝ
  /-- 工作点压力为正 / the operating-point pressure is positive -/
  p₀_pos : 0 < p₀
  /-- 工作点处 $C_p\neq0$ / non-zero $C_p$ at the operating point -/
  Cp_ne : e.dHdT (Tof p₀) p₀ ≠ 0

/-- 沿路径的局部 Joule–Thomson 斜率 $\mu = -(\partial H/\partial p)_T/(\partial H/\partial T)_p$。

The path-local Joule–Thomson slope $\mu = -(\partial H/\partial p)_T/(\partial H/\partial T)_p$. -/
noncomputable def ThrottlingPath.mu {e : EOS} (P : ThrottlingPath e) : ℝ :=
  -(e.dHdp (P.Tof P.p₀) P.p₀) / e.dHdT (P.Tof P.p₀) P.p₀

/-- 理想气体 $V=nRT/p$，显式偏导 $(\partial V/\partial T)_p=nR/p$、$(\partial V/\partial p)_T=-nRT/p^2$；
焓 $H(T,p)=T$（$C_p=1$、$(\partial H/\partial p)_T=0$，Joule–Thomson 实验的理想极限）；$nR>0$ 保证体积正性。

Ideal gas $V=nRT/p$ with explicit $(\partial V/\partial T)_p=nR/p$ and $(\partial V/\partial p)_T=-nRT/p^2$;
enthalpy $H(T,p)=T$ ($C_p=1$, $(\partial H/\partial p)_T=0$, the ideal Joule–Thomson limit); $nR>0$ ensures
positive volume. -/
noncomputable def IdealGasEOS (n R : ℝ) (hnR : 0 < n * R) : EOS where
  V := fun T p => n * R * T / p
  dVdT := fun _ p => n * R / p
  dVdp := fun T p => -(n * R * T / p ^ 2)
  H := fun T _ => T
  dHdp := fun _ _ => 0
  dHdT := fun _ _ => 1
  V_pos_at_p := by
    intro T p hT hp
    exact div_pos (mul_pos hnR hT) hp
  dVdT_eq := by
    intro T p hT
    have h := hasDerivAt_affine_T (n * R) 0 p T
    simpa using h
  dVdp_eq := by
    intro T p hp
    have h := hasDerivAt_inv_T (n * R) 0 p T (ne_of_gt hp)
    simpa using h
  dHdT_eq := by intro T p hp; exact hasDerivAt_id T
  dHdp_eq := by intro T p hp; exact hasDerivAt_const (x := p) T

/-- 含维里型体积修正的显式气体：$V = aT/p + b$、$(\partial V/\partial T)_p = aT/p/T$、
$(\partial V/\partial p)_T = -aT/p^2$；焓 $H(T,p) = (1-\delta)T$，即 $C_p=1-\delta$、$(\partial H/\partial p)_T=0$。

A gas with virial-type volume correction: $V = aT/p + b$, $(\partial V/\partial T)_p = (aT/p)/T$,
$(\partial V/\partial p)_T = -aT/p^2$; enthalpy $H(T,p) = (1-\delta)T$, i.e. $C_p=1-\delta$ and
$(\partial H/\partial p)_T=0$. -/
noncomputable def RealGasEOS (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) : EOS where
  V := fun T p => a * T / p + b
  dVdT := fun T p => a * T / p / T
  dVdp := fun T p => -(a * T / p ^ 2)
  H := fun T _ => (1 - δ) * T
  dHdp := fun _ _ => 0
  dHdT := fun _ _ => 1 - δ
  V_pos_at_p := by
    intro T p hT hp
    have h1 : 0 < a * T / p := div_pos (mul_pos ha hT) hp
    linarith
  dVdT_eq := by
    intro T p hTpos
    have h : HasDerivAt (fun t => a * t / p + b) (a / p) T := hasDerivAt_affine_T a b p T
    have hTne : T ≠ 0 := ne_of_gt hTpos
    have hap : a * T / p / T = a / p := by
      field_simp
    rw [hap]
    exact h
  dVdp_eq := by
    intro T p hp
    have h := hasDerivAt_inv_T a b p T (ne_of_gt hp)
    have hfun : (fun q : ℝ => a * T / q + b) = fun q => a * T / q + b := rfl
    exact h
  dHdT_eq := by
    intro T p hp
    have h : HasDerivAt (fun t : ℝ => (1 - δ) * t) ((1 - δ) * 1) T :=
      (hasDerivAt_id T).const_mul (1 - δ)
    simpa using h
  dHdp_eq := by
    intro T p hp
    exact hasDerivAt_const (x := p) ((1 - δ) * T)

/-- 规范正数常量 $1>0$（固定证明项，使实例化的定义等式可还原）。 -/
theorem one_pos : (0 : ℝ) < 1 := by norm_num

/-- 维里型修正气体（$a=b=1$、$C_p=1$）的专用实例，供主证明使用。 -/
noncomputable abbrev jtModel : EOS := RealGasEOS 1 1 0 one_pos one_pos

end ChemLean.Theory.JouleThomson
