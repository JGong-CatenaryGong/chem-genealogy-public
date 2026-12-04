import Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BET

open ChemLean.Kernel

noncomputable section

/-- BET 线性图正是 kernel 仿射响应模型 `AffineResponse`，其响应为 $b+s x$。
The BET plot is exactly the kernel affine-response model `AffineResponse`, whose response is $b+s x$. -/
theorem betPlot_response (Vm C x : ℝ) :
    (betPlot Vm C).response x = betLinear Vm C x := by
  simp [betPlot, betLinear, betSlope, betIntercept, AffineResponse.response]
  ring

/-- 在 $0<x<1$ 与 $C>0$ 时，等温式分母的两个因子均为正。
For $0<x<1$ and $C>0$, both factors in the isotherm denominator are positive. -/
theorem bet_denom_pos {C x : ℝ} (hC : 0 < C) (hx : 0 < x) (hx1 : x < 1) :
    0 < (1 - x) * (1 + (C - 1) * x) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 + (C - 1) * x := by nlinarith [mul_pos hC hx]
  exact mul_pos h1 h2

/-- BET 等温式在物理定义域 $0<x<1$ 上取正值。
The BET isotherm is positive on the physical domain $0<x<1$. -/
theorem bet_isotherm_pos {Vm C x : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (hx : 0 < x) (hx1 : x < 1) : 0 < betIsotherm Vm C x := by
  unfold betIsotherm
  exact div_pos (mul_pos (mul_pos hVm hC) hx) (bet_denom_pos hC hx hx1)

/-- 卡片明确要求的截距正性：$b=1/(V_m C)>0$。
The intercept positivity explicitly required by the card: $b=1/(V_m C)>0$. -/
theorem bet_intercept_pos {Vm C : ℝ} (hVm : 0 < Vm) (hC : 0 < C) :
    0 < betIntercept Vm C := by
  unfold betIntercept
  exact div_pos one_pos (mul_pos hVm hC)

/-- 反解分母的正性：$s+b=C/(V_m C)>0$，故 $V_m=1/(s+b)$ 不除零。
Positivity of the recovery denominator: $s+b=C/(V_m C)>0$, so $V_m=1/(s+b)$ is not a division by zero. -/
theorem bet_slope_add_intercept_pos {Vm C : ℝ} (hVm : 0 < Vm) (hC : 0 < C) :
    0 < betSlope Vm C + betIntercept Vm C := by
  have hVmC : Vm * C ≠ 0 := mul_ne_zero (ne_of_gt hVm) (ne_of_gt hC)
  have h : betSlope Vm C + betIntercept Vm C = C / (Vm * C) := by
    unfold betSlope betIntercept
    field_simp [hVmC]
    ring
  rw [h]
  exact div_pos hC (mul_pos hVm hC)

/-- BET 等温式的正向线性化：$x/(V(x)(1-x))=1/(V_m C)+(C-1)x/(V_m C)$。
Forward linearization of the BET isotherm:
$x/(V(x)(1-x))=1/(V_m C)+(C-1)x/(V_m C)$. -/
theorem bet_linearization {Vm C x : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (hx : 0 < x) (hx1 : x < 1) :
    linearizedOrdinate (betIsotherm Vm C x) x = betLinear Vm C x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1x : 1 - x ≠ 0 := by linarith
  have hVmC : Vm * C ≠ 0 := mul_ne_zero (ne_of_gt hVm) (ne_of_gt hC)
  have hden : 1 + (C - 1) * x ≠ 0 := by
    have h : 0 < 1 + (C - 1) * x := by nlinarith [mul_pos hC hx]
    exact ne_of_gt h
  unfold linearizedOrdinate betIsotherm betLinear betSlope betIntercept
  field_simp [hx0, h1x, hVmC, hden]

/-- 等温式的等价除法表示 $V(x)=x/((1-x)(b+s x))$，用于反向推导。
Equivalent divisive representation $V(x)=x/((1-x)(b+s x))$ used for the converse direction. -/
theorem betIsotherm_eq_div_linear {Vm C x : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (hx : 0 < x) (hx1 : x < 1) :
    betIsotherm Vm C x = x / ((1 - x) * betLinear Vm C x) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1x : 1 - x ≠ 0 := by linarith
  have hVmC : Vm * C ≠ 0 := mul_ne_zero (ne_of_gt hVm) (ne_of_gt hC)
  have hden : 1 + (C - 1) * x ≠ 0 := by
    have h : 0 < 1 + (C - 1) * x := by nlinarith [mul_pos hC hx]
    exact ne_of_gt h
  unfold betIsotherm betLinear betSlope betIntercept
  field_simp [hx0, h1x, hVmC, hden]

/-- 逐点等价：在 $V_m>0$、$C>0$、$0<x<1$ 时，$V$ 等于 BET 等温式当且仅当
线性化等式成立。除零情形由 Lean 的全定义除法处理，且线性化右端非零，故不引入额外假设。
Pointwise equivalence: for $V_m>0$, $C>0$, and $0<x<1$, $V$ equals the BET isotherm
if and only if the linearized equality holds. The zero case is handled by total division
and the nonzero right-hand side, so no extra hypothesis is introduced. -/
theorem bet_linear_form_iff {Vm C V x : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (hx : 0 < x) (hx1 : x < 1) :
    V = betIsotherm Vm C x ↔ linearizedOrdinate V x = betLinear Vm C x := by
  constructor
  · intro h
    rw [h]
    exact bet_linearization hVm hC hx hx1
  · intro h
    have h1x : 1 - x ≠ 0 := by linarith
    have hVmC : Vm * C ≠ 0 := mul_ne_zero (ne_of_gt hVm) (ne_of_gt hC)
    have hden : 1 + (C - 1) * x ≠ 0 := by
      have hpos : 0 < 1 + (C - 1) * x := by nlinarith [mul_pos hC hx]
      exact ne_of_gt hpos
    have hlin_ne : betLinear Vm C x ≠ 0 := by
      have hval : betLinear Vm C x = (1 + (C - 1) * x) / (Vm * C) := by
        unfold betLinear betIntercept betSlope
        field_simp [hVmC]
      rw [hval]
      exact div_ne_zero hden hVmC
    by_cases hV : V = 0
    · exfalso
      rw [hV] at h
      simp [linearizedOrdinate] at h
      exact hlin_ne h.symm
    · have hV1x : V * (1 - x) ≠ 0 := mul_ne_zero hV h1x
      have hx_eq : x = betLinear Vm C x * (V * (1 - x)) := by
        unfold linearizedOrdinate at h
        exact (div_eq_iff hV1x).mp h
      have hprod : V * (1 - x) = x / betLinear Vm C x := by
        apply (eq_div_iff hlin_ne).mpr
        calc
          V * (1 - x) * betLinear Vm C x = betLinear Vm C x * (V * (1 - x)) := by ring
          _ = x := hx_eq.symm
      have hVeq : V = x / ((1 - x) * betLinear Vm C x) := by
        calc
          V = (V * (1 - x)) / (1 - x) := by field_simp [h1x]
          _ = (x / betLinear Vm C x) / (1 - x) := by rw [hprod]
          _ = x / ((1 - x) * betLinear Vm C x) := by field_simp [h1x, hlin_ne]
      rw [hVeq, ← betIsotherm_eq_div_linear hVm hC hx hx1]

/-- 函数级等价：BET 等温式与线性化形式在整个相对压力区间 $0<x<1$ 上等价。
Function-level equivalence: the BET isotherm and its linearized form agree as predicates
on the whole relative-pressure interval $0<x<1$. -/
theorem bet_isotherm_iff_linearized {Vm C : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (V : ℝ → ℝ) :
    SatisfiesBET Vm C V ↔ SatisfiesLinearizedBET Vm C V := by
  constructor
  · intro h x hx hx1
    rw [h x hx hx1]
    exact bet_linearization hVm hC hx hx1
  · intro h x hx hx1
    exact (bet_linear_form_iff hVm hC hx hx1).mpr (h x hx hx1)

/-- 参数反解：$V_m=1/(s+b)$ 且 $C=1+s/b$。
Parameter recovery: $V_m=1/(s+b)$ and $C=1+s/b$. -/
theorem bet_recover_parameters {Vm C : ℝ} (hVm : 0 < Vm) (hC : 0 < C) :
    Vm = 1 / (betSlope Vm C + betIntercept Vm C) ∧
    C = 1 + betSlope Vm C / betIntercept Vm C := by
  have hVmC : Vm * C ≠ 0 := mul_ne_zero (ne_of_gt hVm) (ne_of_gt hC)
  have hC0 : C ≠ 0 := ne_of_gt hC
  constructor
  · unfold betSlope betIntercept
    field_simp [hVmC, hC0]
    ring
  · unfold betSlope betIntercept
    field_simp [hVmC, hC0]
    ring

/-- 按卡片原顺序陈述的反解：若 $s=(C-1)/(V_m C)$、$b=1/(V_m C)$，则
$V_m=1/(s+b)$、$C=1+s/b$。
Recovery in the card's original order: if $s=(C-1)/(V_m C)$ and $b=1/(V_m C)$, then
$V_m=1/(s+b)$ and $C=1+s/b$. -/
theorem bet_recover_of_slope_intercept {Vm C s b : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (hs : s = betSlope Vm C) (hb : b = betIntercept Vm C) :
    Vm = 1 / (s + b) ∧ C = 1 + s / b := by
  rw [hs, hb]
  exact bet_recover_parameters hVm hC

/-- 反解得到的参数仍为正：$b>0$ 且 $s+b>0$ 给出 $V_m>0$、$C>0$。
Recovered parameters remain positive: $b>0$ and $s+b>0$ give $V_m>0$ and $C>0$. -/
theorem bet_recovered_parameters_pos {s b : ℝ} (hb : 0 < b) (hsum : 0 < s + b) :
    0 < recoverVm s b ∧ 0 < recoverC s b := by
  constructor
  · unfold recoverVm
    exact div_pos one_pos hsum
  · have h : recoverC s b = (s + b) / b := by
      unfold recoverC
      field_simp [ne_of_gt hb]
      ring
    rw [h]
    exact div_pos hsum hb

/-- 斜率–截距的往返：从满足 $b>0$、$s+b>0$ 的线性图参数反解出的 $V_m,C$
重新给出原来的 $s,b$，因此反解映射是双射。
Slope--intercept round trip: the parameters recovered from admissible plot data
($b>0$, $s+b>0$) reproduce the same $s,b$, so the recovery map is bijective. -/
theorem bet_slope_intercept_roundtrip {s b : ℝ} (hb : 0 < b) (hsum : 0 < s + b) :
    betSlope (recoverVm s b) (recoverC s b) = s ∧
    betIntercept (recoverVm s b) (recoverC s b) = b := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hsum0 : s + b ≠ 0 := ne_of_gt hsum
  have hVmC : recoverVm s b * recoverC s b = 1 / b := by
    unfold recoverVm recoverC
    field_simp [hb0, hsum0]
    ring
  constructor
  · unfold betSlope
    rw [hVmC]
    unfold recoverC
    field_simp [hb0]
    ring
  · unfold betIntercept
    rw [hVmC]
    field_simp [hb0]

/-- 反向重构：任意满足 $b>0$、$s+b>0$ 的线性图，在 $0<x<1$ 上重构出的
$V(x)=x/((1-x)(b+s x))$ 正是以反解参数表述的 BET 等温式。
Reconstruction: any plot data with $b>0$ and $s+b>0$ reconstructs, on $0<x<1$,
$V(x)=x/((1-x)(b+s x))$, which is exactly the BET isotherm at the recovered parameters. -/
theorem bet_reconstruct {s b x : ℝ} (hb : 0 < b) (hsum : 0 < s + b)
    (hx : 0 < x) (hx1 : x < 1) :
    x / ((1 - x) * (b + s * x)) =
      betIsotherm (recoverVm s b) (recoverC s b) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1x : 1 - x ≠ 0 := by linarith
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hsum0 : s + b ≠ 0 := ne_of_gt hsum
  have hLpos : 0 < b + s * x := by
    have h : b + s * x = (1 - x) * b + x * (s + b) := by ring
    rw [h]
    exact add_pos (mul_pos (by linarith : 0 < 1 - x) hb) (mul_pos hx hsum)
  unfold betIsotherm recoverVm recoverC
  field_simp [hx0, h1x, hb0, hsum0, ne_of_gt hLpos]
  ring

/-- 参数唯一性：两组正参数若给出相同斜率与截距，则它们相等。
Parameter uniqueness: two positive parameter pairs with the same slope and intercept coincide. -/
theorem bet_parameters_unique {Vm C Vm' C' : ℝ}
    (hVm : 0 < Vm) (hC : 0 < C) (hVm' : 0 < Vm') (hC' : 0 < C')
    (hs : betSlope Vm C = betSlope Vm' C')
    (hb : betIntercept Vm C = betIntercept Vm' C') :
    Vm = Vm' ∧ C = C' := by
  have h1 := bet_recover_parameters hVm hC
  have h2 := bet_recover_parameters hVm' hC'
  constructor
  · rw [h1.1, h2.1, hs, hb]
  · rw [h1.2, h2.2, hs, hb]

end

end BET
