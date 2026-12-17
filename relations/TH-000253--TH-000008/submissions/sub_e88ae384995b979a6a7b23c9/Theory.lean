/-
  Entry module for the relation between TH-000253 (Nonadiabatic Crossing and
  Funnel Dynamics) and TH-000008 (Landau–Zener Transition).

  [English] The shared linear-sweep Landau–Zener layer is identified by
  `ChemRelation.exponent_eq`, `ChemRelation.diabaticSurvival_eq` and
  `ChemRelation.adiabaticSurvival_eq`; the bridge premise is proved in
  `ChemRelation.bridgePremise_holds`.  The composition of the right adiabatic
  survival probability with the left Poisson thinning is
  `ChemRelation.funnelHazard_eq`, `ChemRelation.meanTime_eq`,
  `ChemRelation.survivalTime_eq`, `ChemRelation.meanAttempts_eq` and the
  geometric laws `ChemRelation.survivalAfter_eq`/`cumulativePassage_eq`.  The
  main declaration is `ChemRelation.Result`; the zero-coupling boundary is
  `ChemRelation.zero_coupling_boundary`; the concrete half-transition witness is
  `ChemRelation.Witness.witness_Result`.

  [中文] 共享线性扫掠 Landau–Zener 层由 `ChemRelation.exponent_eq`、
  `ChemRelation.diabaticSurvival_eq`、`ChemRelation.adiabaticSurvival_eq` 识别；
  桥前提在 `ChemRelation.bridgePremise_holds` 中证明。右工件绝热存活概率与左工件
  Poisson 稀释的组合由 `ChemRelation.funnelHazard_eq`、`ChemRelation.meanTime_eq`、
  `ChemRelation.survivalTime_eq`、`ChemRelation.meanAttempts_eq` 及几何律
  `ChemRelation.survivalAfter_eq`/`cumulativePassage_eq` 给出。主声明为
  `ChemRelation.Result`；零耦合边界为 `ChemRelation.zero_coupling_boundary`；
  具体半跃迁见证为 `ChemRelation.Witness.witness_Result`。
-/
import Statements
