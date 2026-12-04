/-
  Theory TH-000120 — RAOULT（理想溶液、Raoult 定律与混合热力学）
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): For an ideal solution at fixed T and p,
  μ_i = μ_i^* + R T ln x_i for every component i, where x_i ≥ 0 and ∑ x_i = 1. If the vapor is
  ideal, chemical equilibrium gives p_i = x_i p_i^*. Mixing pure components to form the
  solution satisfies Δ_mix H = 0, Δ_mix S = -R ∑ n_i ln x_i ≥ 0, and
  Δ_mix G = R T ∑ n_i ln x_i ≤ 0, with 0 ln 0 = 0. The logarithmic terms are strictly positive
  for entropy and strictly negative for Gibbs energy when at least two initial components are
  present with nonzero amounts. Raoult behavior requires ideal intermolecular interactions and,
  for the vapor-pressure form, ideal vapor behavior.

  理论卡（statement_zh）：恒温恒压理想溶液中，任一组元 i 均满足 μ_i = μ_i^* + R T ln x_i，
  其中 x_i ≥ 0 且 ∑ x_i = 1。若蒸气理想，化学平衡给出 p_i = x_i p_i^*。由纯组元形成溶液时，
  Δ_mix H = 0、Δ_mix S = -R ∑ n_i ln x_i ≥ 0、Δ_mix G = R T ∑ n_i ln x_i ≤ 0，并约定
  0 ln 0 = 0。当至少两种初始组元均有非零物质的量时，混合熵严格为正、混合 Gibbs 自由能严格为负。
  Raoult 行为要求理想分子间相互作用，蒸气压形式还要求蒸气理想。

  Module layout / 模块布局：
  * `Definitions` — 模型接口：`IdealSolution`（μ_i = μ_i^* + R T ln x_i，x_i ≥ 0、∑ x_i = 1）、
    `IdealVapor`（ν_i = ν_i^* + R T ln(p_i/p_i^*)）、`Mixture`（n_i ≥ 0、x_i = n_i/∑ n_j、
    Δ_mix H、Δ_mix S、Δ_mix G），以及 `QuantityConvention` 单位约定。
  * `Proofs.Entropy` — 解析核心：`∑ x_i ln x_i ≤ 0` 与严格版本（`Real.log_le_sub_one_of_pos`、
    `Real.log_lt_sub_one_of_pos`）、`∑ n_i ln x_i` 的对应结论、混合量的符号与严格性、退化情形。
  * `Proofs.RaoultLaw` — Raoult 定律的显式推导：两式相减 + `ln` 在正数上的单射
    (`Real.log_injOn_pos`)；化学势的严格单调性与 x → 0⁺ 的 -∞ 极限。
  * `Proofs.Mixing` — 混合热力学的显式（结构无关）形式及其严格版本。
  * `Proofs.Checks` — 具体数值见证（双组元 Raoult 实例、等摩尔混合熵 = 2 ln 2）、
    退化情形 Δ_mix S = 0、以及 x_i = 0 时 x_i > 0 假设必要性的反例。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 公开陈述层：主定理 `Raoult.raoultLaw`、`Raoult.Mixture.mixingLaws`、
    `Raoult.Mixture.mixingLaws_strict`。

  Scope notes / 范围说明：
  * 卡片要求 μ_i 定律在整个 x_i ≥ 0 范围成立；Lean 的 `Real.log 0 = 0` 与卡片
    `0 ln 0 = 0` 约定一致，但物理上 x_i → 0⁺ 时 μ_i → -∞、p_i → 0。因此 Raoult 定律的推导
    明确要求 x_i > 0，边界 x_i = 0 的极限行为由
    `idealChemicalPotential_tendsto_atBot` 记录，并列在 `premise_gaps` 中。
  * "ideal vapor" 用 ν_i = ν_i^* + R T ln(p_i/p_i^*) 建模，并要求纯组元参考匹配
    ν_i^* = μ_i^*；两者都是推导 Raoult 定律所需的显式模型前提，列在 `premise_gaps`。
  * "理想分子间相互作用" 由理想溶液的对数化学势模型承载，不从分子模型重新推导；
    这一适用域边界写入 `premise_gaps` 与 `limitations`。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task
  payload. The only kernel import is `ChemLean.Kernel.Thermo` (which brings `ChemLean.Kernel.Units`
  and `ChemLean.Kernel.Dimensions`); the artifact does not import the umbrella `Mathlib` module.

  工具链：leanprover/lean4:v4.36.0（Mathlib v4.36.0）与 kernel-1.0.0，按任务 payload 固定。
  唯一的 kernel 导入是 `ChemLean.Kernel.Thermo`（它带入 `ChemLean.Kernel.Units` 与
  `ChemLean.Kernel.Dimensions`）；本工件不导入全量 `Mathlib` 模块。
-/
import Statements
