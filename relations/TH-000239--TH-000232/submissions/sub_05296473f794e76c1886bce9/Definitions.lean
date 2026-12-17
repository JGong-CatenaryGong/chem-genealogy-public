import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# 关系定义：延迟激基缔合物光子计数桥 / Relation definitions

【中文】本模块不改变双方接口，只加入关系层定义：

* `ChemRelation.excimerBranchPopulation` 按左端自己的简并/非简并分支选择激基缔合物布居；
* `ChemRelation.excimerPhotonCount` 以 `kDr` 为激基缔合物辐射损失速率、以 `photonYield`
  为每次损失收集到的光子数，对物理时间 `t > 0` 做理想全时积分；
* `ChemRelation.ExcimerPhotonCountingBridge kD kDr photonYield` 是显式物理桥前提：
  `kDr > 0`、`kDr ≤ kD`、`kDr = kD` 且 `photonYield = 1`，即左端总损失 `kD` 全部为辐射损失，
  且每次辐射损失恰好收集一个光子；
* `ChemRelation.initialMonomerBranchingYield` 记录符号映射：把左端 `kfM` 与 `kM`
  分别送入右端 `kr` 与 `knr`，右端量子产率在此仅作为初始单体形成激基缔合物的分支概率。

[English] This module leaves both endpoint interfaces unchanged and adds only relation-layer
objects: the left endpoint's own degenerate/nondegenerate branch selector, an ideal complete-time
excimer photon-count integral with radiative loss rate `kDr` and collected-photon yield
`photonYield`, the explicit physical bridge `ExcimerPhotonCountingBridge`, and the symbol map under
which the right quantum yield is read as the initial monomer's excimer-formation branching
probability.
-/

noncomputable section

open MeasureTheory

namespace ChemRelation

/-- Select the left endpoint's own excimer population branch. -/
def excimerBranchPopulation (N0 kM kfM kD : ℝ) (t : ℝ) : ℝ :=
  if EXCIMERKIN.gamma kM kfM = kD then
    EXCIMERKIN.excimerPopulationDeg N0 kfM (EXCIMERKIN.gamma kM kfM) t
  else
    EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t

/-- Ideal complete-time collected photon count of the delayed excimer channel.
    The left endpoint supplies only total loss `kD`; `kDr` is the relation-layer radiative part and
    `photonYield` is the number of collected photons per radiative loss event. -/
def excimerPhotonCount (N0 kM kfM kD kDr photonYield : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (photonYield * kDr) * excimerBranchPopulation N0 kM kfM kD t

/-- Explicit physical bridge: the radiative excimer loss is positive, does not exceed the left
    total loss, equals it, and each radiative loss event contributes exactly one collected photon. -/
def ExcimerPhotonCountingBridge (kD kDr photonYield : ℝ) : Prop :=
  0 < kDr ∧ kDr ≤ kD ∧ kDr = kD ∧ photonYield = 1

/-- Symbol map from the left formation/loss rates to the right single-state radiative/nonradiative
    rates. The resulting right yield is used only as a branching probability, not as a claim that
    monomer-to-excimer formation itself emits a photon. -/
def initialMonomerBranchingYield (N0 kM kfM : ℝ) : ℝ :=
  PHOTONQY.quantumYield N0 kfM kM

end ChemRelation

end
