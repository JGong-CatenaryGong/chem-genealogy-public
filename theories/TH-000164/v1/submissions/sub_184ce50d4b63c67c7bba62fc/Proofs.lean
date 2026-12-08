import Proofs.Derivation
import Proofs.Assembly
import Proofs.Checks

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  Proofs module / 证明模块汇总.

  【中文】本模块汇总三个证明子模块：
  * `Proofs.Derivation` — 状态函数层面的伸缩求和 `hess_telescoping`、各步焓变之和等于总焓变
    `ProcessDecomposition.stepSum_eq_totalDeltaH`、路径无关性 `hess_path_independent`、
    反转变号 `Step.reverse_deltaH` 与共享约定解包定理
    `ProcessDecomposition.steps_share_convention`；
  * `Proofs.Assembly` — 反应层面的组装：反应步焓变 `FormationModel.reactionStep_deltaH`、
    单位进度 `reactionStep_deltaH_one`、缩放 `reactionStep_deltaH_scale`、
    反转 `reactionStep_reverse_deltaH` / `reactionStep_reverse_returns`、
    合成 `reactionStep_deltaH_compose`、配平性的保持 `IsBalanced.reverse` /
    `IsBalanced.compose` / `IsBalanced.scale`，以及反应步链的实例化
    `ReactionStepPath.toProcessDecomposition` 与 `hess_reaction_assembly`；
  * `Proofs.Checks` — 具体模型、非空性与非平凡性检验。

  [English] This module aggregates the three proof submodules:
  * `Proofs.Derivation` — state-function telescoping `hess_telescoping`, equality of the step
    sum with the total enthalpy change `ProcessDecomposition.stepSum_eq_totalDeltaH`, path
    independence `hess_path_independent`, sign change under reversal `Step.reverse_deltaH`,
    and the unpacking theorem for the shared convention
    `ProcessDecomposition.steps_share_convention`;
  * `Proofs.Assembly` — reaction-level assembly: the enthalpy change of a reaction step
    `FormationModel.reactionStep_deltaH`, unit extent `reactionStep_deltaH_one`, scaling
    `reactionStep_deltaH_scale`, reversal `reactionStep_reverse_deltaH` /
    `reactionStep_reverse_returns`, composition `reactionStep_deltaH_compose`, preservation of
    balance `IsBalanced.reverse` / `IsBalanced.compose` / `IsBalanced.scale`, and the
    instantiation of a reaction-step chain `ReactionStepPath.toProcessDecomposition` with
    `hess_reaction_assembly`;
  * `Proofs.Checks` — concrete models, non-vacuity and nontriviality checks.
-/
