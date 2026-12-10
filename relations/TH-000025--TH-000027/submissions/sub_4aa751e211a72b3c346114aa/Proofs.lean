/-
  Relation artifact — TH-000025 (Einstein A/B Coefficient Detailed-Balance Relation)
  versus TH-000027 (Fluorescence-Phosphorescence).
  Proofs module: the relation lemmas.

  Main line of the relation:

  * `bridge_detailedBalance` (bridge B2) — for every level scheme `L`, the
    mapped quadruple satisfies the left card's detailed-balance predicate
    `g1 * B12 = g2 * B21`.  The proof is the right card's own branching algebra.
  * `bridgeLeftCoefficient_holds` — the left card's displayed absorption
    coefficient `(g2 / g1) * B21`, evaluated on the mapped quadruple, equals the
    mapped `B12`, i.e. the right card's phosphorescence yield.
  * `bridgeRatio_holds` — the left card's ratio form, instantiated through its
    own theorem `Einstein.detailedBalance_iff_ratio`, yields the equality
    `Phi_P / Phi_F = g2 / g1`.
  * `phosphorescenceRatio_via_left_formula` — composing the previous two items
    with elementary algebra recovers the right card's main result
    `Phi_P / Phi_F = (kISC / kF) * (kP / (kP + kNR))`.  The right card's main
    theorem is therefore exactly an instance of the left card's ratio form.
  * `quotient_equality_iff` — the shared algebraic skeleton: `a / b = c / d` iff
    `a * d = c * b` for nonzero denominators; both cards are instances.
  * `einstein_detailedBalance_negative_B21`, `einstein_not_imply_positive_yield`
    — non-entailment: the left predicate admits a negative `B21`, so it cannot
    imply the right card's positivity requirement.  The left card's solution set
    strictly contains the image of the bridge.
  * `same_ratio_different_yield`, `scaled_ratio_invariant` — the ratio form is a
    coarse observable: it is invariant under a common rescaling of `k_F` and
    `k_ISC`, so it cannot separate level schemes with different absolute
    phosphorescence yields.

  关系工件 —— TH-000025 与 TH-000027，证明模块：关系引理。

  关系主线：

  * `bridge_detailedBalance`（桥 B2）—— 对每个能级方案 `L`，映射后的四元组满足左卡的
    细平衡谓词 `g1 * B12 = g2 * B21`；证明即右卡自身的分支代数。
  * `bridgeLeftCoefficient_holds` —— 左卡显示的吸收系数 `(g2 / g1) * B21` 在映射四元组
    上等于映射后的 `B12`，也就是右卡的磷光产率。
  * `bridgeRatio_holds` —— 通过左卡自己的定理 `Einstein.detailedBalance_iff_ratio`，
    左卡的比值形式给出 `Phi_P / Phi_F = g2 / g1`。
  * `phosphorescenceRatio_via_left_formula` —— 把上两条与初等代数复合，重新得到右卡的
    主结论 `Phi_P / Phi_F = (kISC / kF) * (kP / (kP + kNR))`。因此右卡主定理恰是左卡
    比值形式的一个实例。
  * `quotient_equality_iff` —— 共享的代数骨架：分母非零时 `a / b = c / d` 当且仅当
    `a * d = c * b`；两张卡都是它的实例。
  * `einstein_detailedBalance_negative_B21`、`einstein_not_imply_positive_yield` —— 非蕴含：
    左谓词允许负的 `B21`，故不可能蕴含右卡的正性要求；左卡的解集严格包含桥的像。
  * `same_ratio_different_yield`、`scaled_ratio_invariant` —— 比值形式是粗糙的可观测量：
    它在 `k_F`、`k_ISC` 共同缩放时不变，故无法区分绝对磷光产率不同的能级方案。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChemRelation

/-! ## Bridge B2: the left card's detailed balance holds on the mapped image -/

/-- For every level scheme `L`, the mapped Einstein quadruple satisfies the left
    card's degeneracy-weighted detailed-balance predicate
    `g1 * B12 = g2 * B21`.

    This is bridge premise B2.  It is *proved* from the right card's branching
    algebra, not assumed: with `g1 = k_F`, `g2 = k_ISC * k_P / (k_P + k_NR)`,
    `B12 = Phi_P`, `B21 = Phi_F`, both sides equal
    `k_F * k_ISC * k_P / ((k_F + k_ISC + k_IC) * (k_P + k_NR))`.

    对每个能级方案 `L`，映射后的 Einstein 四元组满足左卡的带权细平衡谓词
    `g1 * B12 = g2 * B21`。

    这是桥前提 B2。它由右卡的分支代数*证明*而非假设：取 `g1 = k_F`、
    `g2 = k_ISC * k_P / (k_P + k_NR)`、`B12 = Phi_P`、`B21 = Phi_F` 时，两边都等于
    `k_F * k_ISC * k_P / ((k_F + k_ISC + k_IC) * (k_P + k_NR))`。 -/
theorem bridge_detailedBalance (L : FluorPhos.LevelScheme) : bridgeDetailedBalance L := by
  have hS1 : L.kF + L.kISC + L.kIC ≠ 0 := ne_of_gt L.s1Total_pos
  have hT1 : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  unfold bridgeDetailedBalance Einstein.detailedBalance mappedG1 mappedG2 mappedB12 mappedB21
    FluorPhos.LevelScheme.phosphorescenceYield FluorPhos.LevelScheme.fluorescenceYield
    FluorPhos.LevelScheme.intersystemCrossingYield
    FluorPhos.LevelScheme.tripletPhosphorescenceBranching
    FluorPhos.branchingRatio FluorPhos.LevelScheme.s1Total FluorPhos.LevelScheme.t1Total
  field_simp

/-! ## Bridge B3: the mapped denominators do not vanish -/

/-- The mapped lower "degeneracy" `k_F` is nonzero (it is strictly positive).

    映射后的下“简并度” `k_F` 非零（严格为正）。 -/
theorem mappedG1_ne_zero (L : FluorPhos.LevelScheme) : mappedG1 L ≠ 0 := by
  show L.kF ≠ 0
  exact ne_of_gt L.kF_pos

/-- The mapped `B21` (the fluorescence yield) is strictly positive.

    映射后的 `B21`（荧光产率）严格为正。 -/
theorem mappedB21_pos (L : FluorPhos.LevelScheme) : 0 < mappedB21 L := by
  show 0 < L.fluorescenceYield
  exact L.fluorescenceYield_pos

/-- The mapped `B21` is nonzero.

    映射后的 `B21` 非零。 -/
theorem mappedB21_ne_zero (L : FluorPhos.LevelScheme) : mappedB21 L ≠ 0 :=
  ne_of_gt (mappedB21_pos L)

/-- Bridge premise B3: both denominators occurring in the left card's displayed
    formulas are nonzero.

    桥前提 B3：左卡显示公式中出现的两个分母都非零。 -/
theorem bridgeDenominators_holds (L : FluorPhos.LevelScheme) : bridgeDenominators L :=
  ⟨mappedG1_ne_zero L, mappedB21_ne_zero L⟩

/-! ## The two cards' ratio forms coincide on the image -/

/-- The left card's cross-multiplied predicate and its ratio form are equivalent
    on the mapped quadruple (this is the left card's own
    `Einstein.detailedBalance_iff_ratio`, instantiated).

    左卡的交叉相乘谓词与其比值形式在映射四元组上等价（即左卡自身的
    `Einstein.detailedBalance_iff_ratio` 的实例）。 -/
theorem bridge_cross_iff_ratio (L : FluorPhos.LevelScheme) :
    Einstein.detailedBalance (mappedG1 L) (mappedG2 L) (mappedB12 L) (mappedB21 L) ↔
      mappedB12 L / mappedB21 L = mappedG2 L / mappedG1 L :=
  Einstein.detailedBalance_iff_ratio (mappedG1_ne_zero L) (mappedB21_ne_zero L)

/-- The left card's ratio form holds on the mapped quadruple; the proof uses the
    left card's theorem `Einstein.detailedBalance_iff_ratio` together with the
    bridge B2.

    左卡比值形式在映射四元组上成立；证明用左卡定理
    `Einstein.detailedBalance_iff_ratio` 与桥 B2。 -/
theorem bridgeRatio_holds (L : FluorPhos.LevelScheme) : bridgeRatio L :=
  (bridge_cross_iff_ratio L).mp (bridge_detailedBalance L)

/-- The mapped ratio `g2 / g1` is literally the right card's main formula.

    映射比值 `g2 / g1` 恰是右卡的主公式。 -/
theorem mappedG2_div_mappedG1 (L : FluorPhos.LevelScheme) :
    mappedG2 L / mappedG1 L = (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := by
  have hF : L.kF ≠ 0 := ne_of_gt L.kF_pos
  have hT1 : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  unfold mappedG2 mappedG1 FluorPhos.LevelScheme.t1Total
  field_simp

/-- **Key relation lemma.**  The right card's main ratio can be read off from
    the left card's ratio form: `Phi_P / Phi_F = g2 / g1` on the mapped quadruple.

    **关键关系引理。** 右卡的主比值可以从左卡的比值形式读出：在映射四元组上
    `Phi_P / Phi_F = g2 / g1`。 -/
theorem phosphorescenceRatio_via_left (L : FluorPhos.LevelScheme) :
    L.phosphorescenceYield / L.fluorescenceYield = mappedG2 L / mappedG1 L := by
  have h := bridgeRatio_holds L
  unfold bridgeRatio mappedB12 mappedB21 at h
  exact h

/-- **The right card's main result, derived through the left card's ratio
    biconditional.**  Composing `phosphorescenceRatio_via_left` with the
    elementary identity `mappedG2_div_mappedG1` gives exactly the right card's
    public statement `FluorPhos.phosphorescenceRatio_formula`.

    **右卡主结论，经左卡比值双条件句导出。** 把 `phosphorescenceRatio_via_left` 与
    初等恒等式 `mappedG2_div_mappedG1` 复合，恰好得到右卡的公开陈述
    `FluorPhos.phosphorescenceRatio_formula`。 -/
theorem phosphorescenceRatio_via_left_formula (L : FluorPhos.LevelScheme) :
    L.phosphorescenceYield / L.fluorescenceYield =
      (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := by
  rw [phosphorescenceRatio_via_left L, mappedG2_div_mappedG1 L]

/-- The left card's displayed absorption coefficient `(g2 / g1) * B21`, evaluated
    on the mapped quadruple, equals the mapped `B12` (the phosphorescence yield).
    This is the left card's own theorem
    `Einstein.absorptionCoefficient_eq_of_detailedBalance`, instantiated.

    左卡显示的吸收系数 `(g2 / g1) * B21` 在映射四元组上等于映射后的 `B12`
    （磷光产率）。这是左卡自身定理
    `Einstein.absorptionCoefficient_eq_of_detailedBalance` 的实例。 -/
theorem bridgeLeftCoefficient_holds (L : FluorPhos.LevelScheme) :
    bridgeLeftCoefficient L :=
  Einstein.absorptionCoefficient_eq_of_detailedBalance (mappedG1_ne_zero L)
    (bridge_detailedBalance L)

/-- The same identity written against the right card's yield name: the left
    card's absorption coefficient on the image *is* the phosphorescence yield.

    同一恒等式用右卡的产率名写出：像上的左卡吸收系数*就是*磷光产率。 -/
theorem absorptionCoefficient_eq_phosphorescenceYield (L : FluorPhos.LevelScheme) :
    Einstein.absorptionCoefficient (mappedG1 L) (mappedG2 L) (mappedB21 L) =
      L.phosphorescenceYield :=
  bridgeLeftCoefficient_holds L

/-- The left card's intrinsic per-sublevel form holds on the image whenever the
    mapped upper "degeneracy" is nonzero: `B12 / g2 = B21 / g1`.  This is the
    left card's `Einstein.detailedBalance_iff_perSublevel_eq` instantiated.

    只要映射后的上“简并度”非零，左卡的内禀逐子能级形式在像上成立：
    `B12 / g2 = B21 / g1`。这是左卡 `Einstein.detailedBalance_iff_perSublevel_eq`
    的实例。 -/
theorem bridge_perSublevel_eq (L : FluorPhos.LevelScheme) (hg2 : mappedG2 L ≠ 0) :
    Einstein.perSublevelAbsorption (mappedG2 L) (mappedB12 L) =
      Einstein.perSublevelEmission (mappedG1 L) (mappedB21 L) :=
  (Einstein.detailedBalance_iff_perSublevel_eq (mappedG1_ne_zero L) hg2).mp
    (bridge_detailedBalance L)

/-- The left card's reduced-coefficient form holds on the image whenever the
    mapped upper "degeneracy" is nonzero: both mapped coefficients come from one
    reduced coefficient `k`.  This is the left card's
    `Einstein.detailedBalance_iff_exists_reduced` instantiated and exhibits the
    one remaining degree of freedom of the identity.

    只要映射后的上“简并度”非零，左卡的约化系数形式在像上成立：两个映射系数来自同
    一个约化系数 `k`。这是左卡 `Einstein.detailedBalance_iff_exists_reduced` 的实例，
    它显示了该恒等式剩下的唯一自由度。 -/
theorem bridge_exists_reduced (L : FluorPhos.LevelScheme) (hg2 : mappedG2 L ≠ 0) :
    ∃ k : ℝ, mappedB12 L = k / mappedG1 L ∧ mappedB21 L = k / mappedG2 L :=
  (Einstein.detailedBalance_iff_exists_reduced (mappedG1_ne_zero L) hg2).mp
    (bridge_detailedBalance L)

/-- The left card's *bundled* interface `Einstein.TwoLevelEinstein` can be
    instantiated on the image exactly when the mapped upper "degeneracy"
    `k_ISC * k_P / (k_P + k_NR)` is positive (it vanishes when `k_ISC = 0` or
    `k_P = 0`).  This is the precise boundary recorded as the premise gap
    on the left card's bundled positivity fields: the relation is therefore
    stated with the unbundled left predicates, which need no positivity of `g2`.

    左卡的*打包*接口 `Einstein.TwoLevelEinstein` 恰在映射后的上“简并度”
    `k_ISC * k_P / (k_P + k_NR)` 为正时可实例化（当 `k_ISC = 0` 或 `k_P = 0` 时它为零）。
    这正是记录为左卡打包正性字段 premise gap 的精确边界：因此本关系使用无需 `g2` 正性的
    非打包左谓词陈述。 -/
theorem bridge_twoLevel (L : FluorPhos.LevelScheme) (hg2 : 0 < mappedG2 L) :
    ∃ E : Einstein.TwoLevelEinstein,
      E.absorptionCoefficient = mappedB12 L ∧ E.isDetailedBalanced := by
  have hg1pos : 0 < mappedG1 L := by
    show 0 < L.kF
    exact L.kF_pos
  let E : Einstein.TwoLevelEinstein :=
    { g1 := mappedG1 L
      g2 := mappedG2 L
      B12 := mappedB12 L
      B21 := mappedB21 L
      g1_pos := hg1pos
      g2_pos := hg2 }
  exact ⟨E, bridgeLeftCoefficient_holds L, bridge_detailedBalance L⟩

/-! ## The shared algebraic skeleton -/

/-- The quotient-equality skeleton shared by both cards: for nonzero
    denominators, `a / b = c / d` iff `a * d = c * b`.  The left card's
    `detailedBalance ↔ ratio` is this statement with `a = B12`, `b = B21`,
    `c = g2`, `d = g1`; the right card's ratio formula is the same statement
    with `a = Phi_P`, `b = Phi_F`, `c = g2`, `d = g1`.

    两张卡共享的商等式骨架：分母非零时 `a / b = c / d` 当且仅当 `a * d = c * b`。
    左卡的 `detailedBalance ↔ ratio` 取 `a = B12`、`b = B21`、`c = g2`、`d = g1`；
    右卡的比值公式是同一陈述取 `a = Phi_P`、`b = Phi_F`、`c = g2`、`d = g1`。 -/
theorem quotient_equality_iff {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b :=
  div_eq_div_iff hb hd

/-! ## Non-entailment: the left predicate is weaker than the right's positivity -/

/-- The left card's predicate admits a negative `B21` (e.g. all coefficients
    equal to `-1` with unit degeneracies).  Hence the left card alone cannot
    imply the right card's positivity of a "yield".

    左卡谓词允许负的 `B21`（例如简并度取 1、所有系数取 `-1`）。因此单靠左卡不可能
    蕴含右卡关于“产率”的正性。 -/
theorem einstein_detailedBalance_negative_B21 :
    ∃ g1 g2 B12 B21 : ℝ, Einstein.detailedBalance g1 g2 B12 B21 ∧ B21 < 0 :=
  ⟨1, 1, -1, -1, by norm_num [Einstein.detailedBalance], by norm_num⟩

/-- The left card's detailed balance does not imply that `B21` is positive.

    左卡的细平衡不蕴含 `B21` 为正。 -/
theorem einstein_not_imply_positive_yield :
    ¬ (∀ (g1 g2 B12 B21 : ℝ), Einstein.detailedBalance g1 g2 B12 B21 → 0 < B21) := by
  intro h
  have hneg := h 1 1 (-1) (-1) (by norm_num [Einstein.detailedBalance])
  norm_num at hneg

/-- The image of the bridge lies strictly inside the left card's solution set:
    every mapped `B21` is positive, while the left predicate also admits
    negative `B21`.  This is the precise sense in which the left theory is
    weaker and cannot entail the right card's positivity premises.

    桥的像严格位于左卡解集之内：每个映射后的 `B21` 都为正，而左谓词也允许负的
    `B21`。这就是“左理论更弱、无法蕴含右卡正性前提”的精确含义。 -/
theorem image_strictly_inside :
    (∀ L : FluorPhos.LevelScheme, 0 < mappedB21 L) ∧
      (∃ g1 g2 B12 B21 : ℝ, Einstein.detailedBalance g1 g2 B12 B21 ∧ B21 < 0) :=
  ⟨mappedB21_pos, einstein_detailedBalance_negative_B21⟩

/-! ## Coarseness of the ratio: absolute scale is not observed -/

/-- The left card's detailed balance is invariant under a common rescaling of
    `B12` and `B21` (the left card's own `Einstein.detailedBalance_scale`).

    左卡的细平衡在 `B12`、`B21` 共同缩放下不变（左卡自身的
    `Einstein.detailedBalance_scale`）。 -/
theorem einstein_scale_invariance {g1 g2 B12 B21 : ℝ} (c : ℝ)
    (h : Einstein.detailedBalance g1 g2 B12 B21) :
    Einstein.detailedBalance g1 g2 (c * B12) (c * B21) :=
  Einstein.detailedBalance_scale c h

/-- The same invariance, instantiated on the image of the bridge.

    同一不变性，在桥的像上实例化。 -/
theorem bridge_detailedBalance_scaled (L : FluorPhos.LevelScheme) (c : ℝ) :
    Einstein.detailedBalance (mappedG1 L) (mappedG2 L)
      (c * mappedB12 L) (c * mappedB21 L) :=
  einstein_scale_invariance c (bridge_detailedBalance L)

/-- The mapped ratio `g2 / g1` is invariant under a common rescaling of `k_F` and
    `k_ISC`, exactly as the left card's detailed balance is invariant under a
    common rescaling of `B12` and `B21`.  Both main results therefore see only a
    ratio, not an absolute scale.

    映射比值 `g2 / g1` 在 `k_F`、`k_ISC` 共同缩放下不变，正像左卡细平衡在 `B12`、
    `B21` 共同缩放下不变。因此两个主结果都只看到比值，看不到绝对尺度。 -/
theorem scaled_ratio_invariant (L : FluorPhos.LevelScheme) (c : ℝ) (hc : 0 < c) :
    mappedG2 (scaledScheme L c hc) / mappedG1 (scaledScheme L c hc) =
      mappedG2 L / mappedG1 L := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hF : L.kF ≠ 0 := ne_of_gt L.kF_pos
  have hT1 : L.kP + L.kNR ≠ 0 := ne_of_gt L.t1Total_pos
  unfold mappedG2 mappedG1 FluorPhos.LevelScheme.t1Total
  simp only [scaledScheme_kF, scaledScheme_kISC, scaledScheme_kP, scaledScheme_kNR]
  field_simp

/-- The scaled scheme's phosphorescence yield, in closed form.

    缩放后方案的磷光产率闭式。 -/
theorem scaledScheme_phosphorescenceYield (L : FluorPhos.LevelScheme) (c : ℝ)
    (hc : 0 < c) :
    (scaledScheme L c hc).phosphorescenceYield =
      (c * L.kISC / (c * L.kF + c * L.kISC + L.kIC)) * (L.kP / (L.kP + L.kNR)) := by
  rw [FluorPhos.LevelScheme.phosphorescenceYield_eq]
  simp only [scaledScheme_kF, scaledScheme_kISC, scaledScheme_kIC, scaledScheme_kP,
    scaledScheme_kNR]

/-- **The ratio form is a coarse observable.**  There are two level schemes with
    the same mapped ratio `g2 / g1` but different phosphorescence yields: the
    left card's ratio identity (and hence the right card's ratio formula)
    determines only the yield *ratio*, never the individual yields.  This is why
    the relation is a formal/algebraic coincidence of the two ratio statements
    and not a physical identification of the yields themselves.

    **比值形式是粗糙的可观测量。** 存在两个能级方案，其映射比值 `g2 / g1` 相同，但磷光
    产率不同：左卡的比值恒等式（从而右卡的比值公式）只决定产率*比*，从不决定单个
    产率。这正是本关系是两条比值陈述的形式/代数巧合、而非产率本身的物理等同的原因。 -/
theorem same_ratio_different_yield :
    ∃ L₁ L₂ : FluorPhos.LevelScheme,
      mappedG2 L₁ / mappedG1 L₁ = mappedG2 L₂ / mappedG1 L₂ ∧
        L₁.phosphorescenceYield ≠ L₂.phosphorescenceYield := by
  let h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨FluorPhos.Examples.modelA, scaledScheme FluorPhos.Examples.modelA 2 h2, ?_, ?_⟩
  · exact (scaled_ratio_invariant _ 2 h2).symm
  · intro hEq
    have hA : FluorPhos.Examples.modelA.phosphorescenceYield = 3 / 16 :=
      FluorPhos.Examples.modelA_yields.2
    have hB : (scaledScheme FluorPhos.Examples.modelA 2 h2).phosphorescenceYield = 3 / 14 := by
      rw [scaledScheme_phosphorescenceYield]
      simp only [FluorPhos.Examples.modelA]
      norm_num
    rw [hA, hB] at hEq
    norm_num at hEq

end ChemRelation
