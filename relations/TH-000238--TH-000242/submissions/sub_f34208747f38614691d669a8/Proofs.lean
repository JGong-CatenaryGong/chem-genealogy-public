/-
  Bridge proofs for the relation between TH-000238 (Preformed Dimer Mass-Action
  Population Model) and TH-000242 (Excited-State Intramolecular Proton
  Transfer Population and Isotope-Dependent Yield).

  The proved mathematical coincidence is that both accepted binary population
  splits are instances of the same canonical fraction `r/(1+r)` with
  complementary part `1/(1+r)`:

  * left:  `r = (√(1 + 8KC) - 1)/2`,   `2d/C = r/(1+r)`, `m/C = 1/(1+r)`;
  * right: `q = k_PT/k_N`,             `Y_T = q/(1+q)`, `1 - Y_T = 1/(1+q)`.

  The bridge also constructs, for every left `(K, C)`, a concrete right
  parameter record with `q = r` and proves `2d/C = Y_T` and
  `m/C = 1 - Y_T`.  This is a numerical/algebraic identification only; the
  physical processes (ground-state association and excited-state proton
  transfer) are not identified (BP5 is excluded), and no kinetic or
  thermodynamic derivation of `K` or `k_PT` is asserted (BP6 remains open).

  本文件给出 TH-000238 与 TH-000242 关系的桥证明。已证明的数学巧合是：双方
  已接受的二元布居分配都是同一个规范分数 `r/(1+r)` 及其互补量 `1/(1+r)` 的
  实例（左侧 `r = (√(1+8KC)-1)/2`，右侧 `q = k_PT/k_N`）。桥还对每个左侧
  `(K, C)` 构造一个满足 `q = r` 的具体右侧参数记录，并证明 `2d/C = Y_T`、
  `m/C = 1 - Y_T`。这仅是数值/代数识别；两个物理过程（基态缔合与激发态质子
  转移）不被识别（BP5 被排除），也不声称从动力学或热力学推导 `K` 或 `k_PT`
  （BP6 保持 open）。
-/
import Definitions

namespace ChemRelation

noncomputable section

/-! ## Canonical binary-fraction form on the left -/

/-- **BP1, monomer part.**  For `K > 0` and `C > 0`, the accepted monomer
    fraction is the canonical complementary fraction `1/(1+r)` with
    `r = (√(1 + 8KC) - 1)/2`.

    BP1 单体部分：在 `K > 0`、`C > 0` 时，已接受单体分数是
    `r = (√(1 + 8KC) - 1)/2` 的规范互补分数 `1/(1+r)`。 -/
theorem left_monomerFraction_canonical {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    DIMEREQ.monomerFraction K C = binaryComplement (effectiveLeftRatio K C) := by
  rw [DIMEREQ.monomerFraction_eq hK hC]
  unfold binaryComplement effectiveLeftRatio
  have hs : 1 < DIMEREQ.discriminantSqrt K C :=
    DIMEREQ.one_lt_discriminantSqrt hK hC
  have h1 : 1 + DIMEREQ.discriminantSqrt K C ≠ 0 := by linarith
  have h2 : 1 + (DIMEREQ.discriminantSqrt K C - 1) / 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- **BP1, dimer part.**  For `K > 0` and `C > 0`, the accepted dimer-unit
    fraction is the canonical fraction `r/(1+r)`.

    BP1 二聚体部分：在 `K > 0`、`C > 0` 时，已接受二聚体单元分数是规范分数
    `r/(1+r)`。 -/
theorem left_dimerFraction_canonical {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    DIMEREQ.dimerFraction K C = binaryFraction (effectiveLeftRatio K C) := by
  rw [DIMEREQ.dimerFraction_eq hK hC, left_monomerFraction_canonical hK hC]
  unfold binaryFraction binaryComplement
  have hs : 1 < DIMEREQ.discriminantSqrt K C :=
    DIMEREQ.one_lt_discriminantSqrt hK hC
  have h2 : 1 + effectiveLeftRatio K C ≠ 0 := by
    unfold effectiveLeftRatio
    linarith
  field_simp [h2]
  ring

/-- **BP1 proof.**  Both accepted left fractions are canonical binary
    fractions of the effective ratio `r = (√(1 + 8KC) - 1)/2`.

    BP1 证明：左侧两个已接受分数都是有效比 `r` 的规范二元分数。 -/
theorem leftCanonicalBridge_proof {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    leftCanonicalBridge K C :=
  ⟨left_dimerFraction_canonical hK hC, left_monomerFraction_canonical hK hC⟩

/-! ## Canonical binary-fraction form on the right -/

/-- **BP2, yield part.**  For every right parameter record `p`, the accepted
    branch yield is the canonical fraction `q/(1+q)` with `q = k_PT/k_N`.

    BP2 产率部分：对任意右侧参数记录 `p`，已接受分支产率是
    `q = k_PT/k_N` 的规范分数 `q/(1+q)`。 -/
theorem right_branchYield_canonical (p : ESIPT.Params) :
    ESIPT.branchYield p = binaryFraction (effectiveRightRatio p) := by
  unfold ESIPT.branchYield ESIPT.Γ effectiveRightRatio binaryFraction
  have hkN : p.k_N ≠ 0 := ne_of_gt p.hN
  have hΓpos : 0 < p.k_N + p.k_PT := add_pos p.hN p.hPT
  have hΓ : p.k_N + p.k_PT ≠ 0 := ne_of_gt hΓpos
  have hqpos : 0 < p.k_PT / p.k_N := div_pos p.hPT p.hN
  have hq : 1 + p.k_PT / p.k_N ≠ 0 := by linarith
  field_simp [hkN, hΓ, hq]

/-- **BP2, complement part.**  For every right parameter record `p`, the
    normal-loss complement `1 - Y_T` is the canonical complementary fraction
    `1/(1+q)`.

    BP2 互补部分：对任意右侧参数记录 `p`，正常形损失互补量 `1 - Y_T` 是规范
    互补分数 `1/(1+q)`。 -/
theorem right_complement_canonical (p : ESIPT.Params) :
    1 - ESIPT.branchYield p = binaryComplement (effectiveRightRatio p) := by
  rw [ESIPT.branchYield_compl p]
  unfold ESIPT.Γ effectiveRightRatio binaryComplement
  have hkN : p.k_N ≠ 0 := ne_of_gt p.hN
  have hΓpos : 0 < p.k_N + p.k_PT := add_pos p.hN p.hPT
  have hΓ : p.k_N + p.k_PT ≠ 0 := ne_of_gt hΓpos
  have hqpos : 0 < p.k_PT / p.k_N := div_pos p.hPT p.hN
  have hq : 1 + p.k_PT / p.k_N ≠ 0 := by linarith
  field_simp [hkN, hΓ, hq]

/-- **BP2 proof.**  Both accepted right quantities are canonical binary
    fractions of the effective rate ratio `q = k_PT/k_N`.

    BP2 证明：右侧两个已接受量都是有效速率比 `q = k_PT/k_N` 的规范二元分数。 -/
theorem rightCanonicalBridge_proof (p : ESIPT.Params) :
    rightCanonicalBridge p :=
  ⟨right_branchYield_canonical p, right_complement_canonical p⟩

/-! ## Monotonicity of the canonical fraction -/

/-- The canonical binary fraction `r/(1+r)` is strictly increasing for
    positive `r`.  Both accepted monotonicity theorems instantiate this fact
    under the effective-ratio bridge.

    规范二元分数 `r/(1+r)` 在正 `r` 上严格递增；在有效比桥下双方已接受的
    单调性定理都是这一事实的实例。 -/
theorem binaryFraction_lt {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    binaryFraction r₁ < binaryFraction r₂ := by
  have h₂ : 0 < r₂ := lt_trans h₁ h₁₂
  unfold binaryFraction
  rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + r₁)
    (by linarith : (0 : ℝ) < 1 + r₂)]
  nlinarith

/-! ## Effective-ratio match and fraction identification -/

/-- The left effective ratio is positive for `K > 0` and `C > 0`.
    左侧有效比在 `K > 0`、`C > 0` 时为正。 -/
theorem effectiveLeftRatio_pos {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < effectiveLeftRatio K C := by
  unfold effectiveLeftRatio
  have hs := DIMEREQ.one_lt_discriminantSqrt hK hC
  linarith

/-- The left effective ratio is strictly increasing in `C` at fixed `K > 0`.
    固定 `K > 0` 时，左侧有效比关于 `C` 严格递增。 -/
theorem effectiveLeftRatio_lt_of_lt {K C₁ C₂ : ℝ} (hK : 0 < K)
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ < C₂) :
    effectiveLeftRatio K C₁ < effectiveLeftRatio K C₂ := by
  unfold effectiveLeftRatio DIMEREQ.discriminantSqrt
  have harg₁ : 0 ≤ 1 + 8 * K * C₁ := by nlinarith [mul_pos hK hC₁]
  have harg₁₂ : 1 + 8 * K * C₁ < 1 + 8 * K * C₂ := by
    nlinarith [mul_pos hK (sub_pos.mpr hC₁₂)]
  have hs : Real.sqrt (1 + 8 * K * C₁) < Real.sqrt (1 + 8 * K * C₂) :=
    Real.sqrt_lt_sqrt harg₁ harg₁₂
  linarith

/-- The constructed right parameter record has `k_N = 1`.
    构造的右侧参数记录满足 `k_N = 1`。 -/
@[simp] theorem matchedParams_kN (K C : ℝ) (hK : 0 < K) (hC : 0 < C) :
    (matchedParams K C hK hC).k_N = 1 := rfl

/-- The constructed right parameter record has `k_T = 1`.
    构造的右侧参数记录满足 `k_T = 1`。 -/
@[simp] theorem matchedParams_kT (K C : ℝ) (hK : 0 < K) (hC : 0 < C) :
    (matchedParams K C hK hC).k_T = 1 := rfl

/-- The constructed right parameter record has `k_PT = r`.
    构造的右侧参数记录满足 `k_PT = r`。 -/
@[simp] theorem matchedParams_kPT (K C : ℝ) (hK : 0 < K) (hC : 0 < C) :
    (matchedParams K C hK hC).k_PT = effectiveLeftRatio K C := rfl

/-- **BP3 proof.**  The constructed record satisfies the effective-ratio
    match `k_PT/k_N = r`.

    BP3 证明：构造的记录满足有效比匹配 `k_PT/k_N = r`。 -/
theorem ratioMatch_matched {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ratioMatch K C (matchedParams K C hK hC) := by
  unfold ratioMatch effectiveRightRatio
  simp only [matchedParams_kPT, matchedParams_kN]
  norm_num

/-- **BP3 consequence proof.**  Under the constructed ratio match, the left
    dimer-unit fraction equals the right branch yield and the left monomer
    fraction equals the right normal-loss complement.

    BP3 推论证明：在构造的有效比匹配下，左侧二聚体单元分数等于右侧分支产率，
    左侧单体分数等于右侧正常形损失互补量。 -/
theorem fractionIdentification_matched {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    fractionIdentification K C (matchedParams K C hK hC) := by
  have hr := ratioMatch_matched hK hC
  constructor
  · rw [left_dimerFraction_canonical hK hC,
      right_branchYield_canonical (matchedParams K C hK hC)]
    unfold ratioMatch at hr
    rw [hr]
  · rw [left_monomerFraction_canonical hK hC,
      right_complement_canonical (matchedParams K C hK hC)]
    unfold ratioMatch at hr
    rw [hr]

/-- The constructed right records have strictly ordered transfer rates when
    the left concentrations are ordered.

    当左侧浓度有序时，构造的右侧记录的转移速率严格有序。 -/
theorem matchedParams_kPT_lt {K C₁ C₂ : ℝ} (hK : 0 < K) (hC₁ : 0 < C₁)
    (hC₁₂ : C₁ < C₂) :
    (matchedParams K C₁ hK hC₁).k_PT <
      (matchedParams K C₂ hK (lt_trans hC₁ hC₁₂)).k_PT := by
  simp only [matchedParams_kPT]
  exact effectiveLeftRatio_lt_of_lt hK hC₁ hC₁₂


/-! ## Range and inert-parameter boundary facts -/

/-- The left dimer-unit fraction lies strictly between zero and one.
    左侧二聚体单元分数严格位于 0 与 1 之间。 -/
theorem left_dimerFraction_pos {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < DIMEREQ.dimerFraction K C := by
  rw [left_dimerFraction_canonical hK hC]
  unfold binaryFraction
  have hr := effectiveLeftRatio_pos hK hC
  exact div_pos hr (by linarith)

/-- The left dimer-unit fraction is strictly less than one.
    左侧二聚体单元分数严格小于 1。 -/
theorem left_dimerFraction_lt_one {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    DIMEREQ.dimerFraction K C < 1 := by
  rw [left_dimerFraction_canonical hK hC]
  unfold binaryFraction
  have hr := effectiveLeftRatio_pos hK hC
  have hden : 0 < 1 + effectiveLeftRatio K C := by linarith
  rw [div_lt_one hden]
  linarith

/-- Replace the tautomer loss rate `k_T` of a right parameter record.
    替换右侧参数记录的互变异构形损失速率 `k_T`。 -/
def withKT (p : ESIPT.Params) (k_T : ℝ) (hk_T : 0 < k_T) : ESIPT.Params where
  k_N := p.k_N
  k_PT := p.k_PT
  k_T := k_T
  hN := p.hN
  hPT := p.hPT
  hT := hk_T

/-- The right branch yield does not depend on `k_T`; hence the concentration
    dependence of the left dimer fraction cannot be carried by `k_T` alone
    in the right branch yield.  This is an inert-parameter boundary fact, not
    a model identification.

    右侧分支产率与 `k_T` 无关；因此在右侧分支产率中，左侧二聚体分数的浓度
    依赖不能仅由 `k_T` 承载。这是一个惰性参数边界事实，不是模型识别。 -/
theorem branchYield_withKT (p : ESIPT.Params) (k_T : ℝ) (hk_T : 0 < k_T) :
    ESIPT.branchYield (withKT p k_T hk_T) = ESIPT.branchYield p := by
  unfold ESIPT.branchYield ESIPT.Γ withKT
  rfl

/-! ## Boundary: without the ratio match the identification fails -/

/-- The fraction identification is not a universal identity for arbitrary
    parameter choices.  At `K = 1`, `C = 3` the left fractions are
    `(2/3, 1/3)`, while the accepted right witness `ESIPT.witnessParams` has
    `(Y_T, 1 - Y_T) = (1/2, 1/2)`.  This is the concrete boundary that makes
    BP3 an explicit bridge rather than a general identity.

    分数识别不是任意参数下的恒等式。在 `K = 1`、`C = 3` 时左侧分数为
    `(2/3, 1/3)`，而已接受右侧见证 `ESIPT.witnessParams` 给出
    `(Y_T, 1 - Y_T) = (1/2, 1/2)`；这正说明 BP3 是显式桥而不是普遍恒等式。 -/
theorem naive_identification_counterexample :
    ¬ fractionIdentification 1 3 ESIPT.witnessParams := by
  intro h
  have hD : DIMEREQ.dimerFraction 1 3 = 2 / 3 := by
    norm_num [DIMEREQ.dimerFraction, DIMEREQ.dimerConc, DIMEREQ.monomerConc,
      DIMEREQ.discriminantSqrt]
  have hY : ESIPT.branchYield ESIPT.witnessParams = 1 / 2 :=
    ESIPT.witness_branchYield
  have h1 := h.1
  rw [hD, hY] at h1
  norm_num at h1

end

end ChemRelation
