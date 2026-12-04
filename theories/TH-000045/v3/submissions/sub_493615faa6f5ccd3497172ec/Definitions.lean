import ChemLean.Kernel.Response

namespace BET

open ChemLean.Kernel

noncomputable section

/-- BET 多分子层吸附等温式
$V(x)=\frac{V_m C x}{(1-x)(1+(C-1)x)}$，其中 $x$ 为相对压力、$V_m$ 为单层饱和吸附量、$C$ 为 BET 常数。
BET multilayer adsorption isotherm
$V(x)=\frac{V_m C x}{(1-x)(1+(C-1)x)}$, where $x$ is the relative pressure, $V_m$ the monolayer capacity,
and $C$ the BET constant. -/
def betIsotherm (Vm C x : ℝ) : ℝ :=
  Vm * C * x / ((1 - x) * (1 + (C - 1) * x))

/-- BET 线性化纵坐标 $x/(V(x)(1-x))$。
The BET linearized ordinate $x/(V(x)(1-x))$. -/
def linearizedOrdinate (V x : ℝ) : ℝ := x / (V * (1 - x))

/-- BET 线性图斜率 $s=(C-1)/(V_m C)$。
The BET plot slope $s=(C-1)/(V_m C)$. -/
def betSlope (Vm C : ℝ) : ℝ := (C - 1) / (Vm * C)

/-- BET 线性图截距 $b=1/(V_m C)$。
The BET plot intercept $b=1/(V_m C)$. -/
def betIntercept (Vm C : ℝ) : ℝ := 1 / (Vm * C)

/-- BET 线性化右端 $b+s x$。
The right-hand side $b+s x$ of the linearized BET relation. -/
def betLinear (Vm C x : ℝ) : ℝ := betIntercept Vm C + betSlope Vm C * x

/-- 以共享 kernel 的仿射响应接口表示 BET 线性图。
The BET plot represented through the shared kernel affine-response interface. -/
def betPlot (Vm C : ℝ) : AffineResponse where
  slope := betSlope Vm C
  intercept := betIntercept Vm C
  convention :=
    { symbol := "x/(V(1-x))"
      unit := "1/V"
      reference := "BET linear plot with intercept 1/(Vm C) and slope (C-1)/(Vm C)" }

/-- 由线性图参数反解的单层饱和吸附量 $V_m=1/(s+b)$。
The monolayer capacity recovered from the linear plot, $V_m=1/(s+b)$. -/
def recoverVm (s b : ℝ) : ℝ := 1 / (s + b)

/-- 由线性图参数反解的 BET 常数 $C=1+s/b$。
The BET constant recovered from the linear plot, $C=1+s/b$. -/
def recoverC (s b : ℝ) : ℝ := 1 + s / b

/-- 函数 $V$ 在 $0<x<1$ 上处处满足 BET 等温式。
The function $V$ satisfies the BET isotherm everywhere on $0<x<1$. -/
def SatisfiesBET (Vm C : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → x < 1 → V x = betIsotherm Vm C x

/-- 函数 $V$ 在 $0<x<1$ 上处处满足 BET 线性化形式。
The function $V$ satisfies the linearized BET relation everywhere on $0<x<1$. -/
def SatisfiesLinearizedBET (Vm C : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → x < 1 → linearizedOrdinate (V x) x = betLinear Vm C x

end

end BET
