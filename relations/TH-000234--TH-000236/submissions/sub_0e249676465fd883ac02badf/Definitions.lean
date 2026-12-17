/-
  Bridge definitions for the relation between TH-000234 (RIMCONF:
  Restriction of Intramolecular Motion by Accessible-Configuration
  Confinement) and TH-000236 (NCVR: Non-CI Vibronic Relaxation and
  Franck–Condon-Weighted Nonradiative Rates).

  The candidate space fixes a left-hand hard-confinement model `M`
  (accessible domains `Dagg ⊆ Dsol`, free energy `F`, reference `F_R`, funnel
  `C`, and shared Arrhenius parameters `A, k_B, T > 0`) and two right-hand
  golden-rule environments `Eagg`, `Esol` (finite vibronic data, shared
  prefactor `γ > 0` and coupling `V ≠ 0`).  The only object shared by the two
  accepted interfaces is the nonradiative rate constant of the selected
  funnel: the left side computes it from an Arrhenius barrier, the right side
  from a Franck–Condon-weighted density.  The explicit bridge below identifies
  these rate constants; it is kept as a hypothesis and is not derived from
  either accepted artifact.

  候选空间固定左侧硬约束模型 `M` 与右侧两个黄金规则环境 `Eagg`、`Esol`。
  双方已接受接口共有的对象是所选漏斗的非辐射速率常数：左侧由 Arrhenius
  势垒计算，右侧由 Franck–Condon 加权密度计算。下面显式桥把两个速率常数
  识别为同一对象；该识别作为假设保留，并非任一已接受工件的结论。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

open Classical

namespace ChemRelation

/-- Explicit rate-identification bridge.

    The right-hand golden-rule environment rates are identified with the
    left-hand Arrhenius-type domain rates at the aggregate and solution
    accessible domains.  This is the only bridge premise connecting the two
    accepted interfaces; it is an `explicit_hypothesis` (BP1 of the report)
    and is not proved from either artifact.

    显式速率识别桥：把右侧两个黄金规则环境速率分别识别为左侧聚集体域与
    溶液域上的 Arrhenius 型速率。此桥是双方接口之间唯一的连接前提（报告
    中的 BP1），作为显式假设保留，不由任一工件推出。 -/
structure RateBridge {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa] [Fintype ιs] [Fintype κs]
    (Eagg : NCVR.GoldenRuleEnvironment ιa κa)
    (Esol : NCVR.GoldenRuleEnvironment ιs κs)
    (A kB T : ℝ) where
  rate_agg_eq : NCVR.environmentRate Eagg =
    RIMCONF.domainRate M A kB T M.Dagg
  rate_sol_eq : NCVR.environmentRate Esol =
    RIMCONF.domainRate M A kB T M.Dsol

/-- Strict-confinement premise.

    The aggregate accessible domain strictly lowers the left-hand
    Arrhenius-type rate constant relative to the solution domain.  TH-000234
    proves only the non-strict inequality `k(Dagg) ≤ k(Dsol)`; this strict
    strengthening is the extra premise (BP2 of the report) that the TH-000236
    comparison theorem needs.  It is *not* derived from the left-hand
    hypotheses: `ChemRelation.witnessNoStrictBridge` shows a left model with
    `Dagg = Dsol` satisfying all left-hand data but violating this premise.

    严格约束前提：聚集体可达域严格降低左侧 Arrhenius 型速率。左侧仅证明
    非严格不等式 `k(Dagg) ≤ k(Dsol)`；该严格加强是右侧比较定理需要的额外
    前提（报告中的 BP2），不能由左侧假设推出。 -/
def StrictRateOrder {Q : Type*} (M : RIMCONF.ConfinementModel Q)
    (A kB T : ℝ) : Prop :=
  RIMCONF.domainRate M A kB T M.Dagg <
    RIMCONF.domainRate M A kB T M.Dsol

/-- The two sides' rate constants are both rates in inverse-time units; the
    bridge identifies the objects, while the prefactors `A` (left) and
    `γ |V|²` (right) are absorbed into the identification. -/
def rateUnitConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "k(D), k_nr, A, γ, V, W, B(D), F, F_R"
  unit := "left: k(D) in inverse-time units from A exp(-B/(k_B T)); right: k_nr and k_r in s⁻¹ with γ the stated constant prefactor; no additional standard state"
  reference := "TH-000234 common reactant reference F_R and TH-000236 weak-coupling golden-rule environment; the relation adds only the explicit rate-identification bridge RateBridge"

end ChemRelation
