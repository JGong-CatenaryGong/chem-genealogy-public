/-
  Relation artifact — root module.

  Task: explore the formal relation between

  * TH-000035, Quantum Yield (left, namespace `QuantumYield`), version 3,
    submission `sub_aa22abedb92d9875651ea52b`; and
  * TH-000088, Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule (right,
    namespace `TRK`), version 3, submission `sub_292b4459d0e79bd249270a80`.

  Module layout (fixed relation layout):

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (source `theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — the bridge data `BridgePremises`, the transition
    weights `trkWeight`, the constructed left-theory network
    `BridgePremises.network`, the explicit rate-mapping bridge
    `IsTRKQuantumYieldNetwork`, and the two positivity fields `me_pos`,
    `hbarSq_pos`;
  * `Proofs.lean` — the proved bridge lemmas:
    `yield_eq_oscillatorStrength` (pointwise identification of the left yield
    with the right oscillator strength), `sum_yields_eq_trkSum`,
    `trk_sum_rule_via_quantumYield` (the right sum rule recovered from the left
    conservation theorem), the shared finite-sum schema
    `normalized_weights_sum_one`, and its two instances;
  * `Statements.lean` — the main declaration `ChemRelation.Result`, the
    concrete non-empty witness `ChemRelation.witness_twoLevel_composition`, and
    the compatibility-boundary lemmas `bad_trkSum` / `bad_no_network` (negative
    transition weight: right sum rule holds, left network does not exist) and
    `truncated_weight_zero` / `truncated_no_network` (zero weights: both the
    canonical commutator and the left network fail);
  * `Theory.lean` (this file) — entry point.

  The relation established is `conditionalComposition`: on the explicit
  candidate space (a finite TRK spectral family `Fin N` with nonnegative
  transition weights `w_k = (E_k - E_n)|x_{kn}|²`, positive `mₑ` and `ℏ²`, and
  the canonical-commutator input `2 ∑_k w_k = ℏ²/mₑ`), the left theory's
  network with channel rates `w_k` has quantum yields exactly equal to the
  right theory's oscillator strengths `f_{kn}`, the left conservation identity
  `∑_k Φ_k = 1` holds, the right sum rule `∑_k f_{kn} = 1` follows from it, the
  yields lie in `[0,1]` and are strictly positive exactly when their channel
  weights are, and the weight total is fixed at the canonical value
  `ℏ²/(2mₑ)`.  Outside the
  nonnegativity premise the two sides are distinguishable: the boundary family
  in `bad_no_network` has a negative weight, satisfies the TRK sum rule, but
  has no left-theory network at all.  Hence the relation is a conditional
  composition of the two formalizations, not an unconditional implication, and
  not an equivalence of the two physical theories.

  关系工件 —— 根模块。已建立的关系为 `conditionalComposition`（条件组合）：
  在显式候选空间上——有限 TRK 光谱族 `Fin N`，跃迁权重
  `w_k = (E_k - E_n)|x_{kn}|²` 非负，`mₑ`、`ℏ²` 为正，并满足正则双对易子输入
  `2 ∑_k w_k = ℏ²/mₑ`——左理论以 `w_k` 为通道速率的网络，其量子产率恰等于右理论
  的振子强度 `f_{kn}`，左守恒恒等式 `∑_k Φ_k = 1` 成立，右求和定则
  `∑_k f_{kn} = 1` 由它推出，且权重总和固定为正则值 `ℏ²/(2mₑ)`。在非负性前提
  之外两侧可区分：`bad_no_network` 中的边界族含负权重，满足 TRK 求和定则，却
  根本不存在左理论网络。因此本关系是两个形式化的条件组合，不是无条件蕴含，
  也不是两个物理理论的等价。
-/
import Statements
