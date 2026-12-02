import Definitions

namespace GibbsPhaseRule

/-- Theory Card formula $F=C-P+2$ for a nonreacting equilibrium.
理论卡中非反应平衡体系的公式 $F=C-P+2$。 -/
abbrev NonReactingPhaseRuleStatement (M : NonReactingEquilibrium) : Prop :=
  M.degreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ) + 2

/-- Theory Card formula $F'=C-P$ after temperature and pressure are fixed.
理论卡中固定温度和压力后的公式 $F'=C-P$。 -/
abbrev FixedTemperaturePressureStatement (M : NonReactingEquilibrium) : Prop :=
  M.fixedTpDegreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ)

/-- Theory Card formula $F=N-r-P+2$ for reacting equilibrium.
理论卡中反应平衡体系的公式 $F=N-r-P+2$。 -/
abbrev ReactingPhaseRuleStatement (M : ReactingEquilibrium) : Prop :=
  M.degreesOfFreedom =
    (M.species : ℤ) - (M.independentReactions : ℤ) - (M.phases : ℤ) + 2

/-- Reduction by additional independent constraints, without new variables.
额外独立约束在不引入新变量时逐项减少自由度。 -/
abbrev ConstrainedPhaseRuleStatement
    (M : NonReactingEquilibrium) (additionalConstraints : ℕ) : Prop :=
  constrainedDegrees M.degreesOfFreedom additionalConstraints =
    (M.components : ℤ) - (M.phases : ℤ) + 2 - (additionalConstraints : ℤ)

end GibbsPhaseRule
