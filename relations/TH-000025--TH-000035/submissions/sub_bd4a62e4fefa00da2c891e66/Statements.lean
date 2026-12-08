/-
  Relation artifact — TH-000025 (Einstein A/B Coefficient Detailed-Balance
  Relation) versus TH-000035 (Quantum Yield).

  Statements module: the main declaration `ChemRelation.Result`, the concrete
  non-empty witness `ChemRelation.witness_balanced_composition`, and the
  compatibility-boundary lemmas showing that the right conservation identity
  does not by itself imply the left detailed-balance identity.

  Main relation result (conditional composition): on the candidate space of a
  two-channel, two-level Einstein rate network with a common radiation spectral
  energy density `rho > 0`, the following hold simultaneously for every
  admissible bridge datum `P` and every network `N` satisfying the explicit
  rate-mapping bridge `IsEinsteinChannelNetwork N P`:

  1. the left card's coefficient equality `(g2/g1) * B21 = B12` is equivalent to
     the equality of the two right-theory quantum yields;
  2. the right conservation identity `sum_i Phi_i = 1` holds;
  3. detailed balance `g1 * B12 = g2 * B21` is equivalent to both yields being
     `1/2`;
  4. both mapped yields are strictly inside `(0, 1)`.

  The boundary lemma `conservation_not_imply_detailedBalance` exhibits a
  concrete admissible network where the right conservation identity holds but
  the left detailed-balance identity fails; hence the relation is a conditional
  composition, not a result equivalence.

  关系工件 —— TH-000025（Einstein 系数细平衡关系）与 TH-000035（量子产率）。

  陈述模块：主声明 `ChemRelation.Result`、具体非空见证
  `ChemRelation.witness_balanced_composition`，以及说明“右守恒恒等式本身
  不蕴含左细平衡恒等式”的相容边界引理。

  主关系结论（条件组合）：在具有公共正辐射谱能量密度 `rho` 的两通道两能级
  Einstein 速率网络候选空间上，对每个可行桥数据 `P` 与每个满足显式速率映射桥
  `IsEinsteinChannelNetwork N P` 的网络 `N`，以下同时成立：

  1. 左卡片系数等式 `(g2/g1) * B21 = B12` 等价于右理论两个量子产率相等；
  2. 右守恒恒等式 `sum_i Phi_i = 1` 成立；
  3. 细平衡 `g1 * B12 = g2 * B21` 等价于两个产率均为 `1/2`；
  4. 两个映射产率都严格位于 `(0, 1)`。

  边界引理 `conservation_not_imply_detailedBalance` 给出一个具体的可行网络：
  右守恒恒等式成立而左细平衡恒等式失败；因此本关系是条件组合，不是结果等价。
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

/-! ## Concrete bridge data -/

/-- Balanced concrete bridge data: `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 2`,
    `rho = 1`.  The degeneracy-weighted rates are both `2`.

    平衡的具体桥数据：`g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 2`、`rho = 1`；
    两个带简并度权重的速率都是 `2`。 -/
def balancedData : BridgePremises where
  g1 := 2
  g2 := 1
  B12 := 1
  B21 := 2
  rho := 1
  g1_pos := by norm_num
  g2_pos := by norm_num
  B12_pos := by norm_num
  B21_pos := by norm_num
  rho_pos := by norm_num

/-- Unbalanced concrete bridge data: `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 1`,
    `rho = 1`.  The rates are `2` and `1`, the yields are `2/3` and `1/3`, and
    `g1 * B12 = 2 != 1 = g2 * B21`.

    不平衡的具体桥数据：`g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 1`、`rho = 1`；
    速率为 `2` 与 `1`，产率为 `2/3` 与 `1/3`，且 `g1 * B12 = 2 != 1 = g2 * B21`。 -/
def unbalancedData : BridgePremises where
  g1 := 2
  g2 := 1
  B12 := 1
  B21 := 1
  rho := 1
  g1_pos := by norm_num
  g2_pos := by norm_num
  B12_pos := by norm_num
  B21_pos := by norm_num
  rho_pos := by norm_num

/-! ## Main declaration -/

/-- **Main relation result (conditional composition).**  For every admissible
    bridge datum `P` and every two-channel first-order network `N` whose rates
    are the degeneracy-weighted Einstein rates at the common radiation density
    `rho` (the explicit bridge premise `IsEinsteinChannelNetwork N P`):

    1. the left card's absorption-coefficient equality
       `(g2/g1) * B21 = B12` if and only if the two right-theory quantum yields
       are equal;
    2. the right conservation identity `sum_i Phi_i = 1` holds;
    3. the left detailed-balance identity `g1 * B12 = g2 * B21` if and only if
       each channel yield is `1/2`;
    4. both mapped yields are strictly inside `(0, 1)`.

    The proof composes the accepted left theorem
    `Einstein.absorptionCoefficient_eq_iff` with the accepted right theorem
    `QuantumYield.sum_quantumYield_eq_one` through the bridge lemmas in
    `ChemRelation`.  No conclusion is asserted outside the candidate space.

    **主关系结论（条件组合）。** 对每个可行桥数据 `P` 与每个两通道一阶网络
    `N`——其速率为公共辐射密度 `rho` 下带简并度权重的 Einstein 速率（显式桥前提
    `IsEinsteinChannelNetwork N P`）：

    1. 左卡片吸收系数等式 `(g2/g1) * B21 = B12` 当且仅当右理论两个量子产率相等；
    2. 右守恒恒等式 `sum_i Phi_i = 1` 成立；
    3. 左细平衡恒等式 `g1 * B12 = g2 * B21` 当且仅当每个通道产率为 `1/2`；
    4. 两个映射产率都严格位于 `(0, 1)`。

    证明通过 `ChemRelation` 中的桥引理，把已接受的左定理
    `Einstein.absorptionCoefficient_eq_iff` 与右定理
    `QuantumYield.sum_quantumYield_eq_one` 复合起来；候选空间之外不声称任何结论。 -/
theorem Result (P : BridgePremises)
    (N : QuantumYield.ParallelDecayNetwork Bool)
    (hN : IsEinsteinChannelNetwork N P) :
    (Einstein.absorptionCoefficient P.g1 P.g2 P.B21 = P.B12 ↔
        QuantumYield.quantumYield N true =
          QuantumYield.quantumYield N false) ∧
      ((∑ b : Bool, QuantumYield.quantumYield N b) = 1 ∧
        (∀ b : Bool, 0 ≤ QuantumYield.quantumYield N b ∧
          QuantumYield.quantumYield N b ≤ 1) ∧
        (∀ b : Bool, 0 < QuantumYield.quantumYield N b ↔ 0 < N.rate b)) ∧
      (Einstein.detailedBalance P.g1 P.g2 P.B12 P.B21 ↔
        QuantumYield.quantumYield N true = 1 / 2) ∧
      (0 < QuantumYield.quantumYield N true ∧
        QuantumYield.quantumYield N true < 1) :=
  ⟨leftCard_iff_yields_eq P N hN,
    QuantumYield.quantum_yield_theorem N,
    detailedBalance_iff_yield_half P N hN,
    ⟨yield_true_pos P N hN, yield_true_lt_one P N hN⟩⟩

/-! ## Concrete non-empty witness -/

/-- **Non-empty witness of the main relation.**  The concrete balanced network
    `balancedData.network` has rates `2` and `2`, hence yields `1/2` and `1/2`;
    it satisfies the explicit rate-mapping bridge, the left detailed-balance
    identity `2 * 1 = 1 * 2`, and the left card's coefficient equality
    `(1/2) * 2 = 1`.  This shows that all hypotheses of `ChemRelation.Result`
    are simultaneously satisfiable and that the conclusion is not vacuous.

    **主关系的非空见证。** 具体平衡网络 `balancedData.network` 的速率为 `2` 与
    `2`，故产率为 `1/2` 与 `1/2`；它满足显式速率映射桥、左细平衡恒等式
    `2 * 1 = 1 * 2` 以及左卡片系数等式 `(1/2) * 2 = 1`。这说明
    `ChemRelation.Result` 的全部假设可同时满足且结论非空。 -/
theorem witness_balanced_composition :
    IsEinsteinChannelNetwork balancedData.network balancedData ∧
      Einstein.detailedBalance 2 1 1 2 ∧
      QuantumYield.quantumYield balancedData.network true = 1 / 2 ∧
      QuantumYield.quantumYield balancedData.network true =
        QuantumYield.quantumYield balancedData.network false ∧
      ((∑ b : Bool, QuantumYield.quantumYield balancedData.network b) = 1) ∧
      Einstein.absorptionCoefficient 2 1 2 = (1 : ℝ) := by
  refine ⟨balancedData.network_isEinsteinChannelNetwork, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Einstein.detailedBalance]
  · norm_num [QuantumYield.quantumYield, QuantumYield.totalRate, balancedData,
      BridgePremises.network, BridgePremises.upRate, BridgePremises.downRate,
      Fintype.sum_bool]
  · norm_num [QuantumYield.quantumYield, QuantumYield.totalRate, balancedData,
      BridgePremises.network, BridgePremises.upRate, BridgePremises.downRate,
      Fintype.sum_bool]
  · exact QuantumYield.sum_quantumYield_eq_one balancedData.network
  · norm_num [Einstein.absorptionCoefficient]

/-! ## Compatibility boundary / distinguishability -/

/-- **Boundary: conservation does not imply detailed balance.**  The concrete
    unbalanced network `unbalancedData.network` satisfies every right-theory
    hypothesis and the right conservation identity `sum_i Phi_i = 1`, but the
    left detailed-balance identity fails (`2 * 1 != 1 * 1`).  Its yields are
    concretely `2/3` and `1/3`.  Hence the right result does not imply the left
    identity even inside the mapped class: the relation is a conditional
    composition, not a result equivalence, and the two sides are distinguishable
    by the numerical yields.

    **边界：守恒不蕴含细平衡。** 具体不平衡网络 `unbalancedData.network`
    满足右理论全部假设与右守恒恒等式 `sum_i Phi_i = 1`，但左细平衡恒等式失败
    （`2 * 1 != 1 * 1`），其产率具体为 `2/3` 与 `1/3`。因此即便在映射类内部，
    右结果也不蕴含左恒等式：本关系是条件组合而非结果等价，两侧可由产率数值区分。 -/
theorem conservation_not_imply_detailedBalance :
    (∑ b : Bool, QuantumYield.quantumYield unbalancedData.network b) = 1 ∧
      (QuantumYield.quantumYield unbalancedData.network true = 2 / 3 ∧
        QuantumYield.quantumYield unbalancedData.network false = 1 / 3) ∧
      ¬ Einstein.detailedBalance 2 1 1 1 := by
  refine ⟨QuantumYield.sum_quantumYield_eq_one unbalancedData.network, ?_, ?_⟩
  · constructor <;>
      norm_num [QuantumYield.quantumYield, QuantumYield.totalRate, unbalancedData,
        BridgePremises.network, BridgePremises.upRate, BridgePremises.downRate,
        Fintype.sum_bool]
  · norm_num [Einstein.detailedBalance]

/-- **Boundary: conservation does not imply the left card's coefficient
    equality.**  On the same unbalanced network, the left card's coefficient
    is `(g2/g1) * B21 = (1/2) * 1 = 1/2`, strictly different from `B12 = 1`,
    while the right conservation identity holds.  This is the direct
    distinguishability statement for the left card's own predicate.

    **边界：守恒不蕴含左卡片系数等式。** 在同一不平衡网络上，左卡片系数为
    `(g2/g1) * B21 = (1/2) * 1 = 1/2`，严格不同于 `B12 = 1`，而右守恒恒等式
    成立。这是关于左卡片自身谓词的直接可区分性陈述。 -/
theorem conservation_not_imply_leftCard :
    (Einstein.absorptionCoefficient 2 1 1 ≠ (1 : ℝ)) ∧
      ((∑ b : Bool, QuantumYield.quantumYield unbalancedData.network b) = 1) := by
  refine ⟨?_, QuantumYield.sum_quantumYield_eq_one unbalancedData.network⟩
  norm_num [Einstein.absorptionCoefficient]

/-- **Non-vacuity of the positivity bridge.**  The balanced and unbalanced data
    both satisfy the strict positivity fields of `BridgePremises`, so the
    bridge is not an empty hypothesis: `0 < g1`, `0 < g2`, `0 < B12`,
    `0 < B21`, `0 < rho` hold for both concrete data sets.

    正性桥的非空性。平衡与不平衡数据都满足 `BridgePremises` 的严格正性字段，
    故桥不是空假设：两组具体数据都满足 `0 < g1`、`0 < g2`、`0 < B12`、
    `0 < B21`、`0 < rho`。 -/
theorem witness_positivity_nonvacuous :
    (0 < balancedData.g1 ∧ 0 < balancedData.g2 ∧ 0 < balancedData.B12 ∧
        0 < balancedData.B21 ∧ 0 < balancedData.rho) ∧
      (0 < unbalancedData.g1 ∧ 0 < unbalancedData.g2 ∧
        0 < unbalancedData.B12 ∧ 0 < unbalancedData.B21 ∧ 0 < unbalancedData.rho) :=
  ⟨⟨balancedData.g1_pos, balancedData.g2_pos, balancedData.B12_pos,
      balancedData.B21_pos, balancedData.rho_pos⟩,
    ⟨unbalancedData.g1_pos, unbalancedData.g2_pos, unbalancedData.B12_pos,
      unbalancedData.B21_pos, unbalancedData.rho_pos⟩⟩

end ChemRelation
