/-
  SCF 能量的指数基组外推（TH-000064）—— 陈述层

  中文：本文件陈述卡片中的全部等式与数值定义：
        (D1) 三点比值 $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$；
        (D2) 拟合指数 $B=-\ln(r-1)$；
        (D3) 极限估计 $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$；
        (M)  在连续三个能量满足指数模型且 $0<r-1<1$ 时，$B$ 等于模型指数参数、$E_{\infty}$ 等于完全基组极限。
  英文：This file states every equality and numerical definition of the card:
        (D1) the three-point ratio $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$;
        (D2) the fitted exponent $B=-\ln(r-1)$;
        (D3) the limit estimate $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$;
        (M)  when three successive energies arise from the exponential model and $0<r-1<1$, the fitted
             $B$ equals the model exponent and $E_{\infty}$ equals the complete-basis-set limit.
-/
import Definitions

namespace ChemLean.Theory.SCFBasisExtrapolation

noncomputable section

/-- 卡片陈述 (M)：若 $E_{n-1},E_n,E_{n+1}$ 来自指数模型 $E_k=\text{limit}+A e^{-B_0 k}$（$B_0>0$，$A\neq0$），
    则卡片的 $B=-\ln(r-1)$ 与 $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ 分别等于 $B_0$ 与完全基组极限。
    Card statement (M): if the three energies arise from the exponential model
    $E_k=\text{limit}+A e^{-B_0 k}$ ($B_0>0$, $A\neq0$), then the card's $B=-\ln(r-1)$ and
    $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ equal $B_0$ and the complete-basis-set limit. -/
def exponential_fit_statement (W : SCFExponentialModel) (n : ℕ) : Prop :=
  -Real.log (threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1) = W.exponent ∧
    limitEstimate (W.energy n) (W.energy (n + 1))
        (-Real.log (threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1))
      = W.limit

/-- 卡片陈述 (M')：比值条件 $0<r-1<1$ 在模型内自动成立。该比值是几何级数的公比 $e^{-B_0}$。
    Card statement (M'): the ratio condition $0<r-1<1$ holds automatically inside the model; the
    ratio is the geometric common ratio $e^{-B_0}$. -/
def ratio_condition_statement (W : SCFExponentialModel) (n : ℕ) : Prop :=
  0 < threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1 ∧
    threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1 < 1

/-- 卡片陈述 (N)：极限形式的数值外推。给定连续整数 $n\ge1$ 与正参数 $B_0>0$、$\beta\neq0$，
    若 $E_{n-1},E_n,E_{n+1}$ 满足 $E_k=\alpha+\beta e^{-B_0\,k}$ 且分母非零，则
    $B=-\ln(r-1)=B_0>0$、$E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})=\alpha$。
    Card statement (N): numerical extrapolation in the limit form. Given $n\ge1$ and parameters
    $B_0>0$, $\beta\neq0$, if $E_{n-1},E_n,E_{n+1}$ obey $E_k=\alpha+\beta e^{-B_0\,k}$ with nonzero
    denominator, then the fitted $B=-\ln(r-1)=B_0>0$ and
    $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})=\alpha$. -/
def numerical_statement (Eprev En Enext α β B0 : ℝ) (n : ℕ) : Prop :=
  Eprev = α + β * Real.exp (-B0 * ((n - 1 : ℕ) : ℝ)) →
    En = α + β * (Real.exp (-B0 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-B0)) →
      Enext = α + β * (Real.exp (-B0 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-B0) * Real.exp (-B0)) →
        0 < B0 → β ≠ 0 →
          En - Eprev ≠ 0 →
            0 < -Real.log (threePointRatio Eprev En Enext - 1) ∧
              -Real.log (threePointRatio Eprev En Enext - 1) = B0 ∧
                limitEstimate En Enext (-Real.log (threePointRatio Eprev En Enext - 1)) = α

end

end ChemLean.Theory.SCFBasisExtrapolation
