/-
  Relation artifact — TH-000025 (Einstein A/B Coefficient Detailed-Balance Relation)
  versus TH-000027 (Fluorescence-Phosphorescence).
  Statements module: the main relation declaration `ChemRelation.Result`, the
  per-scheme instantiation bundle, and the concrete non-empty witnesses.

  The established relation is a `mathematicalCoincidence` in the precise sense
  fixed by the candidate space: on the explicitly declared, purely formal symbol
  mapping of `Definitions.lean`, the right card's main ratio result is an exact
  instance of the left card's ratio-form biconditional, and both cards' main
  statements are invariant under a common rescaling of their respective
  conjugate pair `(B12, B21)` / `(k_F, k_ISC)`.  No chemical derivation of
  quantum yields from Einstein coefficients is claimed; neither card supplies
  one, and the left card explicitly defers it to additional kinetic assumptions.

  关系工件 —— TH-000025 与 TH-000027，陈述模块：主关系声明 `ChemRelation.Result`、
  逐方案实例化包，以及具体的非空见证。

  已建立的关系按候选空间的定义是 `mathematicalCoincidence`：在 `Definitions.lean`
  显式声明的、纯形式的符号映射下，右卡的主比值结论恰是左卡比值双条件句的一个精确
  实例，且两张卡片的主陈述各自在“共轭对” `(B12, B21)` / `(k_F, k_ISC)` 的共同缩放下
  不变。本工件不声称任何由 Einstein 系数导出量子产率的化学推导：两张卡片都没有提供
  这种推导，左卡明确把它留给额外的动力学假设。
-/
import Proofs

namespace ChemRelation

/-! ## Per-scheme instantiation bundle -/

/-- The bundle of relation facts that holds for a single level scheme: the left
    card's detailed balance (B2), the left card's nonzero denominators (B3), the
    left card's ratio form, the left card's displayed absorption-coefficient
    identity, and the right card's main ratio formula.

    单个能级方案上成立的关系事实包：左卡的细平衡（B2）、左卡的非零分母（B3）、
    左卡的比值形式、左卡显示吸收系数恒等式，以及右卡的主比值公式。 -/
def SchemaInstantiation (L : FluorPhos.LevelScheme) : Prop :=
  bridgeDetailedBalance L ∧ bridgeDenominators L ∧ bridgeRatio L ∧
    bridgeLeftCoefficient L ∧ bridgeRightFormula L

/-- Every level scheme instantiates the shared schema.

    每个能级方案都实例化该共享骨架。 -/
theorem schemaInstantiation (L : FluorPhos.LevelScheme) : SchemaInstantiation L :=
  ⟨bridge_detailedBalance L, bridgeDenominators_holds L, bridgeRatio_holds L,
    bridgeLeftCoefficient_holds L, phosphorescenceRatio_via_left_formula L⟩

/-- The left card's biconditional `absorptionCoefficient = B12 ↔ detailedBalance`,
    instantiated on the mapped quadruple.  The hypothesis `g1 ≠ 0` of the left
    card's main theorem is discharged by `k_F > 0`; on the image both sides of
    the biconditional are true.

    左卡双条件句 `absorptionCoefficient = B12 ↔ detailedBalance` 在映射四元组上的
    实例。左卡主定理的假设 `g1 ≠ 0` 由 `k_F > 0` 解包；在像上双条件句两边都成立。 -/
theorem bridge_biconditional (L : FluorPhos.LevelScheme) :
    Einstein.absorptionCoefficient (mappedG1 L) (mappedG2 L) (mappedB21 L) = mappedB12 L ↔
      Einstein.detailedBalance (mappedG1 L) (mappedG2 L) (mappedB12 L) (mappedB21 L) :=
  Einstein.absorptionCoefficient_eq_iff (mappedG1_ne_zero L)

/-! ## Concrete non-empty witnesses -/

/-- The mapped quadruple of the right card's model `modelA`
    (`k_F = 2`, `k_ISC = 1`, `k_IC = 1`, `k_P = 3`, `k_NR = 1`) is
    `(g1, g2, B12, B21) = (2, 3/4, 3/16, 1/2)`: all four entries are rational, the
    left card's detailed balance holds (`g1 * B12 = 3/8 = g2 * B21`), and the
    right card's ratio is `3/8 = g2 / g1`.

    右卡模型 `modelA`（`k_F = 2`、`k_ISC = 1`、`k_IC = 1`、`k_P = 3`、`k_NR = 1`）的
    映射四元组为 `(g1, g2, B12, B21) = (2, 3/4, 3/16, 1/2)`：四项均为有理数，左卡的
    细平衡成立（`g1 * B12 = 3/8 = g2 * B21`），右卡的比值为 `3/8 = g2 / g1`。 -/
theorem witness_modelA_core :
    mappedG1 FluorPhos.Examples.modelA = 2 ∧
      mappedG2 FluorPhos.Examples.modelA = 3 / 4 ∧
      mappedB12 FluorPhos.Examples.modelA = 3 / 16 ∧
      mappedB21 FluorPhos.Examples.modelA = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · unfold mappedG2 FluorPhos.LevelScheme.t1Total FluorPhos.Examples.modelA
    norm_num
  · exact FluorPhos.Examples.modelA_yields.2
  · exact FluorPhos.Examples.modelA_yields.1

/-- The concrete witness with all relation facts stated on it: the mapped
    quadruple of `modelA` satisfies the left card's detailed balance and the left
    card's displayed absorption-coefficient identity, and the right card's ratio
    on the same model is `3/8`.

    具体见证，含全部关系事实：`modelA` 的映射四元组满足左卡的细平衡与左卡显示吸收
    系数恒等式，同一模型上右卡的比值为 `3/8`。 -/
theorem witness_modelA :
    bridgeDetailedBalance FluorPhos.Examples.modelA ∧
      bridgeDenominators FluorPhos.Examples.modelA ∧
      bridgeLeftCoefficient FluorPhos.Examples.modelA ∧
      FluorPhos.Examples.modelA.phosphorescenceYield /
          FluorPhos.Examples.modelA.fluorescenceYield =
        mappedG2 FluorPhos.Examples.modelA / mappedG1 FluorPhos.Examples.modelA ∧
      FluorPhos.Examples.modelA.phosphorescenceYield /
          FluorPhos.Examples.modelA.fluorescenceYield = 3 / 8 :=
  ⟨bridge_detailedBalance _,
   bridgeDenominators_holds _,
   bridgeLeftCoefficient_holds _,
   phosphorescenceRatio_via_left _,
   FluorPhos.Examples.modelA_ratio⟩

/-! ## The main relation declaration -/

/-- **Main relation result** (`mathematicalCoincidence`).

    On the candidate space of `report.json` — level schemes of the right card
    `FluorPhos.LevelScheme` mapped to Einstein quadruples by
    `mappedG1`, `mappedG2`, `mappedB12`, `mappedB21`, compared through the left
    card's `Einstein.detailedBalance` / `Einstein.absorptionCoefficient` and the
    right card's yield definitions — the following holds.

    * (R1) the mapped quadruple satisfies the left card's degeneracy-weighted
      detailed balance for every level scheme;
    * (R2) the left card's displayed absorption coefficient equals the right
      card's phosphorescence yield on the image;
    * (R3) the right card's main ratio equals the left card's ratio form on the
      image;
    * (R4) the right card's main formula is recovered through the left card's
      ratio biconditional;
    * (R5) both main statements are invariant under a common rescaling of their
      conjugate pair, so both see only a ratio and not an absolute scale;
    * (R6) the left predicate admits a negative `B21`, so it cannot entail the
      right card's positivity — the left theory is strictly weaker;
    * (R7) the shared ratio is coarse: it does not separate level schemes with
      the same ratio but different phosphorescence yields;
    * (R8) the right card's own two-state model `modelA` gives the concrete
      non-empty witness `(g1, g2, B12, B21) = (2, 3/4, 3/16, 1/2)`.

    **主关系结论**（`mathematicalCoincidence`）。

    在 `report.json` 的候选空间上 —— 右卡 `FluorPhos.LevelScheme` 的能级方案经
    `mappedG1`、`mappedG2`、`mappedB12`、`mappedB21` 映射为 Einstein 四元组，并通过
    左卡的 `Einstein.detailedBalance` / `Einstein.absorptionCoefficient` 与右卡的
    产率定义进行比较 —— 下列结论成立。

    * (R1) 每个能级方案的映射四元组都满足左卡的带权细平衡；
    * (R2) 像上左卡显示的吸收系数等于右卡的磷光产率；
    * (R3) 像上右卡的主比值等于左卡的比值形式；
    * (R4) 右卡的主公式可经左卡的比值双条件句重新得到；
    * (R5) 两个主陈述在各自共轭对的共同缩放下不变，故都只看到比值而非绝对尺度；
    * (R6) 左谓词允许负的 `B21`，故不可能蕴含右卡的正性——左理论严格更弱；
    * (R7) 共享比值是粗糙的：它不能区分比值相同但磷光产率不同的能级方案；
    * (R8) 右卡自身的两态模型 `modelA` 给出具体非空见证
      `(g1, g2, B12, B21) = (2, 3/4, 3/16, 1/2)`。 -/
theorem Result :
    (∀ L : FluorPhos.LevelScheme, bridgeDetailedBalance L) ∧
      (∀ L : FluorPhos.LevelScheme,
        Einstein.absorptionCoefficient (mappedG1 L) (mappedG2 L) (mappedB21 L) =
          L.phosphorescenceYield) ∧
      (∀ L : FluorPhos.LevelScheme,
        L.phosphorescenceYield / L.fluorescenceYield = mappedG2 L / mappedG1 L) ∧
      (∀ L : FluorPhos.LevelScheme, bridgeRightFormula L) ∧
      (∀ (L : FluorPhos.LevelScheme) (c : ℝ),
        Einstein.detailedBalance (mappedG1 L) (mappedG2 L)
          (c * mappedB12 L) (c * mappedB21 L)) ∧
      (∀ (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c),
        mappedG2 (scaledScheme L c hc) / mappedG1 (scaledScheme L c hc) =
          mappedG2 L / mappedG1 L) ∧
      (∃ g1 g2 B12 B21 : ℝ, Einstein.detailedBalance g1 g2 B12 B21 ∧ B21 < 0) ∧
      (∃ L₁ L₂ : FluorPhos.LevelScheme,
        mappedG2 L₁ / mappedG1 L₁ = mappedG2 L₂ / mappedG1 L₂ ∧
          L₁.phosphorescenceYield ≠ L₂.phosphorescenceYield) ∧
      (mappedG1 FluorPhos.Examples.modelA = 2 ∧
        mappedG2 FluorPhos.Examples.modelA = 3 / 4 ∧
        mappedB12 FluorPhos.Examples.modelA = 3 / 16 ∧
        mappedB21 FluorPhos.Examples.modelA = 1 / 2) :=
  ⟨fun L => bridge_detailedBalance L,
   fun L => absorptionCoefficient_eq_phosphorescenceYield L,
   fun L => phosphorescenceRatio_via_left L,
   fun L => phosphorescenceRatio_via_left_formula L,
   fun L c => bridge_detailedBalance_scaled L c,
   fun L c hc => scaled_ratio_invariant L c hc,
   einstein_detailedBalance_negative_B21,
   same_ratio_different_yield,
   witness_modelA_core⟩

end ChemRelation
