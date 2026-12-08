import Statements

/-!
  Theory TH-000164 — Hess's Law and Additivity of Reaction Enthalpy
  (Hess 定律与反应焓加和性)
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): If a process is decomposed into steps $1,\ldots,r$, then
  $\Delta H=\sum_{k=1}^r\Delta H_k$ provided all steps refer to the same standard-state and
  state-variable conventions. Reversing a step changes the sign of its enthalpy change, and
  multiplying a balanced step by a positive factor multiplies its enthalpy change by that factor.
  For a balanced reaction $\sum_i\nu_iA_i=0$,
  $\Delta_rH^\circ=\sum_i\nu_i\Delta H_{f,i}^\circ$ when reactant coefficients are negative and
  product coefficients positive. These are exact state-function bookkeeping identities, not
  evidence that every reaction proceeds through the chosen steps or that all standard enthalpies
  are temperature independent.

  理论卡（statement_zh）：若过程分解为 $1,\ldots,r$ 步，则在各步采用相同标准态和状态变量约定时，
  $\Delta H=\sum_{k=1}^r\Delta H_k$。反转某步会改变其焓变符号，将配平后的某步乘以正因子，
  其焓变也乘以相同因子。对配平反应 $\sum_i\nu_iA_i=0$（反应物系数为负、产物系数为正），
  有 $\Delta_rH^\circ=\sum_i\nu_i\Delta H_{f,i}^\circ$。这些是状态函数的精确记账恒等式，
  并不证明实际反应按所选步骤进行，也不表示所有标准焓均与温度无关。

  Module layout / 模块布局：
  * `Definitions` — 共享约定 `ThermoConvention`、状态函数模型 `EnthalpyStateFunction`、
    单步 `Step` / `Step.deltaH` / `Step.reverse`、链式分解 `StepPath` /
    `ProcessDecomposition`、配平 `ElementComposition` / `IsBalanced`、
    IUPAC 符号约定 `IsSignedConvention`、缩放 `scaleStoich`、
    生成焓模型 `FormationModel` 及其组成焓 / 反应步 / 标准反应焓、反应步链
    `ReactionStep` / `ReactionStepPath`、量纲 `processEnthalpyDimension` /
    `molarReactionEnthalpyDimension` 与 kernel 接口实例 `thermoStateFunction`。
  * `Proofs.Derivation` — 状态函数伸缩求和 `hess_telescoping`、
    `ProcessDecomposition.stepSum_eq_totalDeltaH`、路径无关性 `hess_path_independent`、
    反转变号 `Step.reverse_deltaH`、共享约定解包 `ProcessDecomposition.steps_share_convention`。
  * `Proofs.Assembly` — 反应层面的组装 `FormationModel.reactionStep_deltaH`、
    `reactionStep_deltaH_one`、`reactionStep_deltaH_scale`、
    `reactionStep_reverse_deltaH`、`reactionStep_reverse_returns`、
    `reactionStep_deltaH_compose`、配平性保持 `IsBalanced.reverse` /
    `IsBalanced.compose` / `IsBalanced.scale`、反应步链实例化
    `ReactionStepPath.stepPath` / `toProcessDecomposition` 与 `hess_reaction_assembly`。
  * `Proofs.Checks` — 具体模型 `sampleThermoConvention` / `sampleThermoState` /
    `thermoStepDecomposition` / `h2oAtoms` / `waterReaction` / `halfReaction` /
    `waterFormation` / `waterPathOne` / `waterPathTwo` 与非空性 / 非平凡性检验。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 打包命题 `HessStatement`、主定理 `HESS.hess_main` 以及
    `hess_steps_not_a_mechanism_claim` / `hess_formation_sum` /
    `hess_scale_of_positive_factor` / `hess_reverse_step` / `hess_reaction_chain` /
    `hess_compose_two_steps`。

  Scope notes / 范围说明：主定理 `HESS.hess_main` 只使用理论卡列出的对象。理论卡陈述但未给出
  证明机制的前提作为显式假设保留，并记入 `report.json.premise_gaps`：
  (1) “焓是状态函数”由模型 `EnthalpyStateFunction`（`enthalpy : State → ℝ`）承载，而非推导；
  (2) “各步采用相同标准态和状态变量约定”由 `Step.convention_eq` 字段与共享
  `ThermoConvention` 承载，其解包定理为 `ProcessDecomposition.steps_share_convention`；
  (3) “配平反应”与“反应物系数为负、产物系数为正”分别由显式假设 `IsBalanced` 与
  `IsSignedConvention` 承载；二者都是理论卡陈述中给出的条件，不改变结论的量词；
  (4) 标准态的具体数值（温度、压力）理论卡未指定，模型以 kernel `ReferenceState` 字段承载，
  结论对该字段参数化；
  (5) 生成焓模型 `FormationModel` 显式保留温度参数 `ΔfH : Species → ℝ → ℝ`，因此本工件
  不假设标准焓与温度无关（见 `waterFormation_temperature_dependent`）。
  本工件不声称实际反应按所选步骤进行：`hess_steps_not_a_mechanism_claim` 证明起止状态相同的
  任意两个分解给出相同的各步焓变之和与总焓变。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task
  payload. The only imports outside the package are the kernel modules
  `ChemLean.Kernel.Stoichiometry` and `ChemLean.Kernel.Thermo` (the latter re-exports
  `ChemLean.Kernel.Units` and hence `ChemLean.Kernel.Dimensions`) plus the minimal Mathlib
  modules `Mathlib.Algebra.BigOperators.Group.Finset.Basic`,
  `Mathlib.Algebra.BigOperators.Ring.Finset`, `Mathlib.Algebra.BigOperators.Fin`,
  `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FinCases` and
  `Mathlib.Tactic.NormNum`; the artifact does not import the umbrella `Mathlib` module.
-/
