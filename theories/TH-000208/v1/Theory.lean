import Definitions
import Statements
import Proofs

/-!
# Convex-Hull Phase Coexistence and the Lever Rule (TH-000208)

This artifact formalizes binary bulk-phase coexistence at fixed temperature
and pressure. `IsLowerConvexEnvelope` is the greatest-convex-lower-bound
interface; `envelope_le_twoPhaseMixture` proves the corresponding lower bound
for every feasible two-phase mixture. A global supporting `CommonTangent`
gives equal derivatives and secant slope, equal A and B chemical potentials,
and realization of the equilibrium energy on the contact interval.
`lever_rule` proves both phase-fraction formulas from composition balance.
The primary result is `CONVEXPHASE.convexphase_main`.

The concrete witness uses `g₀(x)=x²` and `g₁(x)=(x-1)²` with common tangent
`y=0`. At `x=1/4`, the β mole fraction is `1/4` and the mixture energy is
strictly below either pure-phase energy. No volume-fraction conversion,
spinodal limit, or nucleation-rate statement is made.

本工件形式化固定温度、压力下的二元体相共存。`IsLowerConvexEnvelope`
给出最大凸下界接口；`envelope_le_twoPhaseMixture` 证明包络低于每个可行
两相混合物。全局支撑 `CommonTangent` 给出导数与割线斜率相等、A/B 化学势
相等以及切线区间上的平衡能实现；`lever_rule` 由组成守恒证明两个相分数
公式。主定理为 `CONVEXPHASE.convexphase_main`。工件不涉及体积分数换算、
旋节极限或成核速率。
-/
