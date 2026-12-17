/-
  Entry module for the relation between TH-000234 (Restriction of
  Intramolecular Motion by Accessible-Configuration Confinement) and TH-000098
  (Fluorescence Anisotropy and Perrin Rotational-Diffusion Relation).

  [English] The relation is a conditional composition, not an equivalence of
  the two theories.  The left hard-confinement model supplies the barrier
  `B(D)` and Arrhenius-type nonradiative funnel rate `k(D)` with
  `k(Dagg) ≤ k(Dsol)`; the right spherical-rotor model supplies the Perrin
  relation `r̄ = r0 θ/(τ + θ)`.  Under the explicit lifetime bridge
  `τ(D) = (kr + k(D))⁻¹`, with a shared added radiative rate `kr > 0`, shared
  `θ > 0`, shared `r0`, and `I0 ≠ 0`, the main declaration
  `ChemRelation.Result` proves `τsol ≤ τagg`, the Perrin evaluations at both
  lifetimes, the sign-dependent anisotropy ordering
  (`r0 > 0` gives `r̄(Dagg) ≤ r̄(Dsol)`; `r0 < 0` reverses it; `r0 = 0` gives
  zero), and the exact difference formula.  The strict branch
  `ChemRelation.strict_anisotropy_distinguishability` shows that a strict rate
  difference is observable in `r̄` when `r0 ≠ 0`; `ChemRelation.zero_radiative_boundary`
  records the `kr = 0` failure of the bridge; `ChemRelation.path_obstruction`
  is the left-only path obstruction.  The concrete witnesses
  `ChemRelation.Witness.witness_Result`, `witness_zero_r0` and
  `witness_negative_r0` instantiate the positive, zero and negative `r0`
  branches.

  [中文] 本关系是条件组合，不是两条理论的等价。左工件硬约束模型提供势垒 `B(D)`
  与 Arrhenius 型非辐射漏斗速率 `k(D)`，并满足 `k(Dagg) ≤ k(Dsol)`；右工件球形
  转子模型提供 Perrin 关系 `r̄ = r0 θ/(τ + θ)`。在显式寿命桥
  `τ(D) = (kr + k(D))⁻¹`、共享的新增辐射速率 `kr > 0`、共享 `θ > 0`、共享 `r0`
  与 `I0 ≠ 0` 下，主声明 `ChemRelation.Result` 证明 `τsol ≤ τagg`、两个寿命处
  的 Perrin 求值、符号依赖的各向异性次序（`r0 > 0` 给出
  `r̄(Dagg) ≤ r̄(Dsol)`；`r0 < 0` 反向；`r0 = 0` 时为零）以及精确差值公式。
  严格分支 `ChemRelation.strict_anisotropy_distinguishability` 表明在
  `r0 ≠ 0` 时严格速率差异可在 `r̄` 中观测；`ChemRelation.zero_radiative_boundary`
  记录 `kr = 0` 时桥的失效；`ChemRelation.path_obstruction` 是仅属于左工件的
  路径阻断。具体见证 `ChemRelation.Witness.witness_Result`、`witness_zero_r0`
  与 `witness_negative_r0` 分别实例化正、零、负 `r0` 分支。
-/
import Statements

/-!
# Conditional composition of TH-000234 and TH-000098

See `ChemRelation.Result` in `Statements.lean` for the primary declaration and
`ChemRelation.Witness.witness_Result` for the concrete non-empty instance.
The bridge premises are explicit hypotheses; no full model or result
equivalence between the two accepted theories is claimed.
-/
