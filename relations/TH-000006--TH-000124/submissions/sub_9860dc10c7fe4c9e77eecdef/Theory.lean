/-
  Relation artifact — root module.

  Task: explore the formal relation between

  * TH-000006, Jarzynski Equality (left, namespace `Jarzynski`), version 3,
    submission `sub_a3c823adb1f8608468502ca4`; and
  * TH-000124, Canonical Partition Function and Thermodynamic Response (right,
    namespace `CANON`), version 3, submission `sub_8c19a1a8dae1a44a2b628640`.

  Module layout (fixed relation layout):

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (source `theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — symbol mapping (`finalEnsemble`, `jarWorkAvg`,
    `jarFreeEnergyDiff`, `workOf`, `leftInitial`, `leftFinal`) and the explicit
    bridge premises B1–B6;
  * `Proofs.lean` — the proved bridge lemmas and the general finite
    non-degenerate Jarzynski identity in the right artifact's language:
    `jarWorkAvg_eq_partition_ratio` (`∑ p e^{-βW} = Z_f/Z_i`),
    `jar_exp_freeEnergy` (`exp(-βΔF) = ∑ p e^{-βW}` with
    `F = -(ln Z)/β`), and the left-instance specializations
    `left_expWork_eq_ratio`, `left_deltaF_eq`, `left_jarzynski_identity`;
  * `Statements.lean` — the main declaration `ChemRelation.Result`, the
    concrete non-empty witness `witness_leftInstance`, and the exclusion points
    `zeroWork_not_identity` / `uniformInitial_not_identity`;
  * `Theory.lean` (this file) — entry point.

  The relation established is `resultEquivalence`: on the shared candidate
  space (finite nonempty labelled microstate set, two energy functions on the
  same labels, unit degeneracy, common inverse temperature `β > 0`, the initial
  state in the canonical distribution, and the work equal to the
  final-minus-initial energy difference) both artifacts describe the same work
  average and the same free-energy difference, and both assert the same
  equality `exp(-βΔF) = ∑_i p_i exp(-βW_i)`. The left artifact proves it by a
  direct two-state exponential computation; the right artifact's canonical
  partition function and Helmholtz free energy yield the general finite
  non-degenerate identity, of which the left instance is the `β = 1`,
  `Bool`-labelled special case. The two sides become distinguishable exactly
  when a bridge premise fails: a constant work assignment or a non-canonical
  initial distribution both break the identity, as the exclusion lemmas show.

  关系工件 —— 根模块。已建立的关系为 `resultEquivalence`（结果等价）：在共享候选
  空间（有限非空带标签微观状态集、同一标签上的两个能量函数、单位简并、公共逆温度
  `β > 0`、初始态为正则分布、功等于末态减初态能量差）上，两侧描述同一个功平均与
  同一个自由能差，并断言同一个等式 `exp(-βΔF) = ∑_i p_i exp(-βW_i)`。左工件通过
  直接二态指数运算证明它；右工件的正则配分函数与 Helmholtz 自由能给出一般有限
  非简并恒等式，左实例即其 `β = 1`、`Bool` 标签的特例。当桥前提失效（常值功赋值
  或非正则初始分布）时两侧可区分，排除点引理给出具体证明。
-/
import Statements
