/-
  Main declaration for the relation between TH-000238 (Preformed Dimer
  Mass-Action Population Model) and TH-000242 (Excited-State Intramolecular
  Proton Transfer Population and Isotope-Dependent Yield).

  Within the explicit candidate space described in `report.json` (left static
  mass-action association `2M ⇌ D` at `K > 0`, `C > 0`; right irreversible
  two-state ESIPT population network at `k_N, k_PT, k_T > 0`; and the
  numerical effective-ratio map `r = (√(1 + 8KC) - 1)/2 = k_PT/k_N`), the
  main declaration proves a **mathematical coincidence**
  (`mathematicalCoincidence`):

  1. both accepted binary population splits have the canonical form
     `r/(1+r)` and `1/(1+r)`;
  2. for every left `(K, C)` there is a concrete right parameter record with
     the same effective ratio, under which the left dimer-unit fraction equals
     the right tautomer branch yield and the left monomer fraction equals the
     right normal-loss complement;
  3. the accepted left monotonicity theorem
     (`DIMEREQ.dimerFraction_lt_of_lt`, increasing `C` at fixed `K`) and the
     accepted right isotope theorem (`ESIPT.isotope_branchYield`, increasing
     `k_PT` at fixed `k_N, k_T`) are both instances of strict monotonicity of
     `r ↦ r/(1+r)` under this ratio match.

  No model equivalence, result equivalence, implication, conditional
  composition, observational equivalence, regime limit, premise dependency,
  distinguishability or refutation between the two accepted theories is
  claimed.  In particular, the ground-state dimer populations are not
  identified with excited-state ESIPT populations, and the association
  constant is not identified with a rate constant.

  本文件给出 TH-000238 与 TH-000242 关系的主声明。在 `report.json` 描述的
  显式候选空间（左侧静态质量作用缔合 `2M ⇌ D`，`K > 0`、`C > 0`；右侧
  不可逆二态 ESIPT 布居网络，`k_N, k_PT, k_T > 0`；以及数值有效比映射
  `r = (√(1 + 8KC) - 1)/2 = k_PT/k_N`）内，主声明证明**数学巧合**
  （`mathematicalCoincidence`）：双方二元布居分配都具有规范形式 `r/(1+r)` 与
  `1/(1+r)`；每个左侧 `(K, C)` 都存在一个具有相同有效比的具体右侧参数记录，
  使左侧二聚体单元分数等于右侧互变异构形分支产率、左侧单体分数等于右侧正常形
  损失互补量；并且已接受的左侧单调性定理与右侧同位素定理在有效比匹配下都是
  `r ↦ r/(1+r)` 严格单调性的实例。不声称模型等价、结果等价、蕴含、条件组合、
  观测等价、极限退化、前提依赖、可区分性或反驳；特别地，不把基态二聚体布居
  识别为激发态 ESIPT 布居，也不把缔合常数识别为速率常数。
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- The statement of the main relation theorem.

    主关系定理的陈述。 -/
def ResultStatement : Prop :=
  (∀ (K C : ℝ), 0 < K → 0 < C → leftCanonicalBridge K C) ∧
  (∀ p : ESIPT.Params, rightCanonicalBridge p) ∧
  (∀ (K C : ℝ), 0 < K → 0 < C →
    ∃ p : ESIPT.Params,
      ratioMatch K C p ∧ fractionIdentification K C p ∧
        0 < ESIPT.branchYield p ∧ ESIPT.branchYield p < 1) ∧
  (∀ (K C₁ C₂ : ℝ), 0 < K → 0 < C₁ → C₁ < C₂ →
    DIMEREQ.dimerFraction K C₁ < DIMEREQ.dimerFraction K C₂ ∧
      ∃ p₁ p₂ : ESIPT.Params,
        p₁.k_N = p₂.k_N ∧ p₁.k_T = p₂.k_T ∧ p₁.k_PT < p₂.k_PT ∧
        ratioMatch K C₁ p₁ ∧ ratioMatch K C₂ p₂ ∧
        fractionIdentification K C₁ p₁ ∧ fractionIdentification K C₂ p₂ ∧
        ESIPT.branchYield p₁ < ESIPT.branchYield p₂)

/-- **Primary theorem.**  The strictly proved relation between TH-000238 and
    TH-000242 is the canonical binary-fraction coincidence, with the explicit
    effective-ratio match and the monotonicity correspondence between the two
    accepted result sets.

    主定理：TH-000238 与 TH-000242 之间严格证明的关系是规范二元分数巧合，包括
    显式有效比匹配以及双方已接受结果集之间的单调性对应。 -/
theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K C hK hC
    exact leftCanonicalBridge_proof hK hC
  · intro p
    exact rightCanonicalBridge_proof p
  · intro K C hK hC
    refine ⟨matchedParams K C hK hC, ratioMatch_matched hK hC,
      fractionIdentification_matched hK hC, ?_, ?_⟩
    · exact ESIPT.branchYield_pos _
    · exact ESIPT.branchYield_lt_one _
  · intro K C₁ C₂ hK hC₁ hC₁₂
    have hC₂ : 0 < C₂ := lt_trans hC₁ hC₁₂
    let p₁ := matchedParams K C₁ hK hC₁
    let p₂ := matchedParams K C₂ hK hC₂
    have hleft : DIMEREQ.dimerFraction K C₁ < DIMEREQ.dimerFraction K C₂ :=
      DIMEREQ.dimerFraction_lt_of_lt hK hC₁ hC₁₂
    have hkpt : p₁.k_PT < p₂.k_PT := by
      change (matchedParams K C₁ hK hC₁).k_PT <
        (matchedParams K C₂ hK hC₂).k_PT
      simpa using matchedParams_kPT_lt hK hC₁ hC₁₂
    have hkN : p₁.k_N = p₂.k_N := rfl
    have hkT : p₁.k_T = p₂.k_T := rfl
    have hright : ESIPT.branchYield p₁ < ESIPT.branchYield p₂ :=
      ESIPT.isotope_branchYield p₁ p₂ hkN hkT hkpt
    refine ⟨hleft, p₁, p₂, hkN, hkT, hkpt, ?_, ?_, ?_, ?_, hright⟩
    · exact ratioMatch_matched hK hC₁
    · exact ratioMatch_matched hK hC₂
    · exact fractionIdentification_matched hK hC₁
    · exact fractionIdentification_matched hK hC₂

namespace Witness

/-- **Concrete nonempty witness.**  At `K = 1`, `C = 1` the left fractions are
    `(2d/C, m/C) = (1/2, 1/2)`; the accepted right witness
    `ESIPT.witnessParams` has `(Y_T, 1 - Y_T) = (1/2, 1/2)`.  At `K = 1`,
    `C = 3` the left fractions are `(2/3, 1/3)` and match the accepted right
    witness `ESIPT.witnessParamsH` with `k_N = 1`, `k_PT = 2`, `k_T = 1`,
    whose yield is `2/3`.  The corresponding constructed matched records
    satisfy the ratio match and the fraction identification, so the main
    theorem is instantiated on nonzero rational fractions.

    具体非空见证：`K = 1`、`C = 1` 时左侧分数为 `(2d/C, m/C) = (1/2, 1/2)`，
    已接受右侧见证 `ESIPT.witnessParams` 给出 `(Y_T, 1 - Y_T) = (1/2, 1/2)`；
    `K = 1`、`C = 3` 时左侧分数为 `(2/3, 1/3)`，与已接受右侧见证
    `ESIPT.witnessParamsH`（`k_N = 1`、`k_PT = 2`、`k_T = 1`，产率 `2/3`）
    匹配。相应的构造记录满足有效比匹配与分数识别，因此主定理在非零有理分数上
    得到实例化。 -/
theorem witness_Result :
    DIMEREQ.dimerFraction 1 1 = 1 / 2 ∧
    DIMEREQ.monomerFraction 1 1 = 1 / 2 ∧
    ESIPT.branchYield ESIPT.witnessParams = 1 / 2 ∧
    1 - ESIPT.branchYield ESIPT.witnessParams = 1 / 2 ∧
    fractionIdentification 1 1 (matchedParams 1 1 (by norm_num) (by norm_num)) ∧
    DIMEREQ.dimerFraction 1 3 = 2 / 3 ∧
    DIMEREQ.monomerFraction 1 3 = 1 / 3 ∧
    ESIPT.branchYield ESIPT.witnessParamsH = 2 / 3 ∧
    fractionIdentification 1 3 (matchedParams 1 3 (by norm_num) (by norm_num)) := by
  have hD1 : DIMEREQ.dimerFraction 1 1 = 1 / 2 := by
    norm_num [DIMEREQ.dimerFraction, DIMEREQ.dimerConc, DIMEREQ.monomerConc,
      DIMEREQ.discriminantSqrt]
  have hM1 : DIMEREQ.monomerFraction 1 1 = 1 / 2 := by
    norm_num [DIMEREQ.monomerFraction, DIMEREQ.monomerConc,
      DIMEREQ.discriminantSqrt]
  have hY1 : ESIPT.branchYield ESIPT.witnessParams = 1 / 2 :=
    ESIPT.witness_branchYield
  have hC1 : 1 - ESIPT.branchYield ESIPT.witnessParams = 1 / 2 := by
    rw [hY1]; norm_num
  have hfi1 : fractionIdentification 1 1
      (matchedParams 1 1 (by norm_num) (by norm_num)) :=
    fractionIdentification_matched (K := 1) (C := 1) (by norm_num) (by norm_num)
  have hD3 : DIMEREQ.dimerFraction 1 3 = 2 / 3 := by
    norm_num [DIMEREQ.dimerFraction, DIMEREQ.dimerConc, DIMEREQ.monomerConc,
      DIMEREQ.discriminantSqrt]
  have hM3 : DIMEREQ.monomerFraction 1 3 = 1 / 3 := by
    norm_num [DIMEREQ.monomerFraction, DIMEREQ.monomerConc,
      DIMEREQ.discriminantSqrt]
  have hY3 : ESIPT.branchYield ESIPT.witnessParamsH = 2 / 3 :=
    ESIPT.witness_branchYieldH
  have hfi3 : fractionIdentification 1 3
      (matchedParams 1 3 (by norm_num) (by norm_num)) :=
    fractionIdentification_matched (K := 1) (C := 3) (by norm_num) (by norm_num)
  exact ⟨hD1, hM1, hY1, hC1, hfi1, hD3, hM3, hY3, hfi3⟩

/-- The constructed matched record at `K = 1`, `C = 1` has the same branch
    yield as the accepted right witness `ESIPT.witnessParams`, and the record
    at `K = 1`, `C = 3` has the same yield as `ESIPT.witnessParamsH`.

    在 `K = 1`、`C = 1` 时构造的匹配记录与已接受右侧见证 `ESIPT.witnessParams`
    具有相同分支产率；在 `K = 1`、`C = 3` 时与 `ESIPT.witnessParamsH` 相同。 -/
theorem witness_matched_yields :
    ESIPT.branchYield (matchedParams 1 1 (by norm_num) (by norm_num)) =
        ESIPT.branchYield ESIPT.witnessParams ∧
    ESIPT.branchYield (matchedParams 1 3 (by norm_num) (by norm_num)) =
        ESIPT.branchYield ESIPT.witnessParamsH := by
  constructor
  · rw [right_branchYield_canonical ESIPT.witnessParams,
      right_branchYield_canonical (matchedParams 1 1 (by norm_num) (by norm_num))]
    unfold binaryFraction
    have h1 : effectiveRightRatio (matchedParams 1 1 (by norm_num) (by norm_num)) = 1 := by
      unfold effectiveRightRatio
      simp only [matchedParams_kPT, matchedParams_kN]
      norm_num [effectiveLeftRatio, DIMEREQ.discriminantSqrt]
    have h2 : effectiveRightRatio ESIPT.witnessParams = 1 := by
      unfold effectiveRightRatio ESIPT.witnessParams
      norm_num
    rw [h1, h2]
  · rw [right_branchYield_canonical ESIPT.witnessParamsH,
      right_branchYield_canonical (matchedParams 1 3 (by norm_num) (by norm_num))]
    unfold binaryFraction
    have h1 : effectiveRightRatio (matchedParams 1 3 (by norm_num) (by norm_num)) = 2 := by
      unfold effectiveRightRatio
      simp only [matchedParams_kPT, matchedParams_kN]
      norm_num [effectiveLeftRatio, DIMEREQ.discriminantSqrt]
    have h2 : effectiveRightRatio ESIPT.witnessParamsH = 2 := by
      unfold effectiveRightRatio ESIPT.witnessParamsH
      norm_num
    rw [h1, h2]

/-- Monotone correspondence on the concrete witnesses: increasing `C` from
    `1` to `3` at `K = 1` strictly increases the left dimer fraction, and the
    matched right records give the same strict ordering of branch yields
    (`1/2 < 2/3`), in agreement with the accepted isotope theorem.

    具体见证上的单调对应：在 `K = 1` 时把 `C` 从 `1` 增加到 `3` 严格提高左侧
    二聚体分数，匹配的右侧记录给出相同的分支产率严格序（`1/2 < 2/3`），与已
    接受同位素定理一致。 -/
theorem witness_monotone :
    DIMEREQ.dimerFraction 1 1 < DIMEREQ.dimerFraction 1 3 ∧
    ESIPT.branchYield (matchedParams 1 1 (by norm_num) (by norm_num)) <
      ESIPT.branchYield (matchedParams 1 3 (by norm_num) (by norm_num)) ∧
    ESIPT.branchYield ESIPT.witnessParams <
      ESIPT.branchYield ESIPT.witnessParamsH := by
  have hleft : DIMEREQ.dimerFraction 1 1 < DIMEREQ.dimerFraction 1 3 :=
    DIMEREQ.dimerFraction_lt_of_lt (K := 1) (C₁ := 1) (C₂ := 3)
      (by norm_num) (by norm_num) (by norm_num)
  have hright : ESIPT.branchYield
      (matchedParams 1 1 (by norm_num) (by norm_num)) <
      ESIPT.branchYield (matchedParams 1 3 (by norm_num) (by norm_num)) := by
    have hk := matchedParams_kPT_lt (K := 1) (C₁ := 1) (C₂ := 3)
      (by norm_num) (by norm_num) (by norm_num)
    have hkN : (matchedParams 1 1 (by norm_num) (by norm_num)).k_N =
        (matchedParams 1 3 (by norm_num) (by norm_num)).k_N := rfl
    have hkT : (matchedParams 1 1 (by norm_num) (by norm_num)).k_T =
        (matchedParams 1 3 (by norm_num) (by norm_num)).k_T := rfl
    exact ESIPT.isotope_branchYield _ _ hkN hkT hk
  have horig : ESIPT.branchYield ESIPT.witnessParams <
      ESIPT.branchYield ESIPT.witnessParamsH :=
    ESIPT.witness_isotope_numeric
  exact ⟨hleft, hright, horig⟩

end Witness

end

end ChemRelation
