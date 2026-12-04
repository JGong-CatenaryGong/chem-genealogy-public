import Definitions

namespace BET

open ChemLean.Kernel

noncomputable section

/-- 卡片陈述的第一部分：在 $V_m>0$、$C>0$ 且 $0<x<1$ 时，函数 $V$ 满足 BET 等温式
当且仅当它满足线性化形式。
The first card claim: for $V_m>0$, $C>0$, and $0<x<1$, a function $V$ satisfies the BET isotherm
if and only if it satisfies the linearized form. -/
abbrev BETLinearizationStatement (Vm C : ℝ) (V : ℝ → ℝ) : Prop :=
  0 < Vm ∧ 0 < C ∧ (SatisfiesBET Vm C V ↔ SatisfiesLinearizedBET Vm C V)

/-- 卡片陈述的第二部分：由斜率 $s=(C-1)/(V_m C)$ 与截距 $b=1/(V_m C)$
反解 $V_m=1/(s+b)$ 与 $C=1+s/b$。
The second card claim: the slope $s=(C-1)/(V_m C)$ and intercept $b=1/(V_m C)$
recover $V_m=1/(s+b)$ and $C=1+s/b$. -/
abbrev BETRecoveryStatement (Vm C : ℝ) : Prop :=
  Vm = 1 / (betSlope Vm C + betIntercept Vm C) ∧
    C = 1 + betSlope Vm C / betIntercept Vm C

end

end BET
