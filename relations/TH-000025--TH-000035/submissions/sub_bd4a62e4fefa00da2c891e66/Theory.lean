/-
  Relation artifact — root module.

  Task: explore the formal relation between

  * TH-000025, Einstein A/B Coefficient Detailed-Balance Relation (left,
    namespace `Einstein`), version 3, submission
    `sub_fdd11855e9da51582acc5542`; and
  * TH-000035, Quantum Yield (right, namespace `QuantumYield`), version 3,
    submission `sub_aa22abedb92d9875651ea52b`.

  Module layout (fixed relation layout):

  * `Proofs/LeftInterface.lean` — verbatim interface copy of the left theory
    (source `theory_no` / `version` / `submission_id` in the header);
  * `Proofs/RightInterface.lean` — verbatim interface copy of the right theory;
  * `Definitions.lean` — the bridge data `BridgePremises`, the concrete
    two-channel network `BridgePremises.network`, the explicit rate-mapping
    bridge `IsEinsteinChannelNetwork`, and the symbol-mapping definitions;
  * `Proofs.lean` — the proved bridge lemmas:
    `yields_eq_iff_rates_eq` (yield equality iff rate equality),
    `detailedBalance_iff_yields_eq` (left detailed balance iff the two mapped
    yields are equal), `leftCard_iff_yields_eq` (composition with the left
    primary theorem `Einstein.absorptionCoefficient_eq_iff`),
    `detailedBalance_iff_yield_half` (composition with the right conservation
    theorem `QuantumYield.sum_quantumYield_eq_one`), and the positivity /
    interiority lemmas;
  * `Statements.lean` — the main declaration `ChemRelation.Result`, the concrete
    non-empty witness `ChemRelation.witness_balanced_composition`, and the
    compatibility-boundary lemmas `conservation_not_imply_detailedBalance` /
    `conservation_not_imply_leftCard`;
  * `Theory.lean` (this file) — entry point.

  The relation established is `conditionalComposition`: on the explicit
  candidate space (a two-level system with positive degeneracies and positive
  Einstein B coefficients, one common positive radiation spectral energy
  density `rho`, and a two-channel first-order network whose rates are the
  degeneracy-weighted Einstein rates `g1 B12 rho` and `g2 B21 rho`), the left
  card's coefficient equality `(g2/g1) B21 = B12` is equivalent to the equality
  of the right theory's two quantum yields, the right conservation identity
  `sum_i Phi_i = 1` holds, and detailed balance is equivalent to both yields
  being `1/2`.  The right conservation identity alone does not imply the left
  detailed-balance identity: the concrete unbalanced network in
  `conservation_not_imply_detailedBalance` has yields `2/3` and `1/3` and
  satisfies conservation while violating `g1 B12 = g2 B21`.  Hence the relation
  is a conditional composition rather than a result equivalence, and the two
  sides are distinguishable by the numerical yields exactly when the bridge or
  the balanced-yield condition fails.

  关系工件 —— 根模块。已建立的关系为 `conditionalComposition`（条件组合）：
  在显式候选空间（两能级系统，简并度与 Einstein B 系数均为正，单一公共正辐射
  谱能量密度 `rho`，以及速率为带简并度权重的 Einstein 速率
  `g1 B12 rho`、`g2 B21 rho` 的两通道一阶网络）上，左卡片系数等式
  `(g2/g1) B21 = B12` 等价于右理论两个量子产率相等，右守恒恒等式
  `sum_i Phi_i = 1` 成立，且细平衡等价于两个产率均为 `1/2`。右守恒恒等式
  本身不蕴含左细平衡恒等式：`conservation_not_imply_detailedBalance` 中的具体
  不平衡网络产率为 `2/3` 与 `1/3`，满足守恒却违反 `g1 B12 = g2 B21`。因此本
  关系是条件组合而非结果等价；当桥前提或平衡产率条件失效时，两侧可由产率数值
  区分。
-/
import Statements
