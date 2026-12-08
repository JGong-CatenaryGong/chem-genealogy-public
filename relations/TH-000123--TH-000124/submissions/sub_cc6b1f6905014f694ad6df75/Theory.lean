/-
  Relation artifact — root module.

  Task: explore the formal relation between

  * TH-000123, Boltzmann–Gibbs Statistical Entropy (left, namespace `Boltz`),
    version 3, submission `sub_f0d5d712475f76165e1a039c`; and
  * TH-000124, Canonical Partition Function and Thermodynamic Response (right,
    namespace `CANON`), version 3, submission `sub_8c19a1a8dae1a44a2b628640`.

  Module layout (fixed relation layout):

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (source `theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — symbol mapping (`canonicalProb`, `leftEntropy`,
    `rightEntropy`), the explicit bridge premises B1–B5, and the `Bridge`
    bundling structure;
  * `Proofs.lean` — the proved relation lemmas: the entropy agreement
    `entropy_agreement`, the definitional bridge
    `gibbsEntropy_eq_kB_mul_gibbsEntropyOf`, the composition
    `composed_entropy_bounds`, the distinguishability
    `strict_entropy_of_ne_canonical`, and the degeneration
    `entropy_eq_boltzmann_of_energy_const`;
  * `Statements.lean` — the main declaration `ChemRelation.Result`, the
    concrete bridge witness `witness_flatBridge`, the exclusion point
    `tilted_not_uniform`, the strictness result
    `tilted_entropy_lt_boltzmann`, and the distinguishability witness
    `distinguish_flat_twoState`;
  * `Theory.lean` (this file) — entry point.

  The relation established is `resultEquivalence`: on the shared candidate space
  (finite microstate space, fixed energy levels, positive `β` and `k_B`, with
  the left probability vector mapped to the right canonical distribution), the
  left Gibbs entropy `-k_B ∑ p_i log p_i` and the right thermodynamic entropy
  `k_B (ln Z + β U)` are the same real number.  The left maximum-entropy bound
  composes with the right canonical ensemble, and the two quantities are
  distinguishable exactly when the bridge premise "p is canonical" fails.

  关系工件 —— 根模块。任务：在固定候选空间内探索左右两条已形式化理论之间的
  严格可证明关系。已建立的关系为 `resultEquivalence`（结果等价）：在共享候选
  空间（有限微观状态空间、固定能级、正 `β` 与正 `k_B`，且左侧概率向量映射为
  右侧正则分布）上，左侧 Gibbs 熵 `-k_B ∑ p_i log p_i` 与右侧热力学熵
  `k_B (ln Z + β U)` 是同一个实数。左侧最大熵界与右侧正则系综可组合，且当桥前提
  “`p` 为正则分布”失效时两者可区分。
-/
import Statements
