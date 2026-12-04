/-
  ChemRelation — proof hub for the relation between TH-000015 Competitive
  Inhibition (namespace `COMP`) and TH-000022 Uncompetitive Inhibition
  (namespace `UNCOMP`).

  On the matched-parameter bridge the two card-level rate observables are

      leftRate  B S = V·S / (αL·K + S),      rightRate B S = V·S / (K + αR·S),

  with `V > 0`, `K > 0`, `αL > 0`, `αR > 0`.  Both have the same positive
  numerator `V·S` for `S > 0`, so every pointwise comparison of the two rates
  reduces to a comparison of the two denominators `αL·K + S` and `K + αR·S`.
  All comparison criteria below are derived from that single observation:

  * equality at one point `S > 0`  ⟺  `(αL − 1)·K = (αR − 1)·S`;
  * identity on `S ≥ 0`            ⟺  `αL = 1 ∧ αR = 1`;
  * two readings at `S = K`, `2K`  ⟺  `αL = 1 ∧ αR = 1`;
  * `leftRate S < rightRate S`     ⟺  `(αR − 1)·S < (αL − 1)·K`;
  * at a matched factor `α > 1` the two curves cross exactly at `S = K`,
    both taking the value `V/(1 + α)`.

  Module map / 模块内容:
  * real-algebra helpers, explicit forms of the observables;
  * pointwise comparison criteria and the single-point agreement criterion;
  * function identity, the two-point criterion;
  * order criteria, the matched-factor crossing and the factor bound;
  * the unique crossing point;
  * the shared mixed-inhibition parent and the family coincidence;
  * apparent-parameter geometry;
  * reciprocal (Lineweaver–Burk) symmetry at a matched factor;
  * the common inhibitory effect;
  * the mechanism-level transfer;
  * card-level anchors derived from the two cards' primary declarations.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Definitions

namespace ChemRelation

open MatchedParameterBridge

/-! ## Real-algebra helpers -/

/-- 正实数左乘的严格序判据（中文）：`0 < a` 时 `a * b < a * c ↔ b < c`。

Strict-order criterion for left multiplication by a positive real:
`a * b < a * c ↔ b < c` when `0 < a`. -/
theorem mul_lt_mul_left_iff {a b c : ℝ} (ha : 0 < a) : a * b < a * c ↔ b < c :=
  ⟨fun h => lt_of_mul_lt_mul_left h (le_of_lt ha), fun h => mul_lt_mul_of_pos_left h ha⟩

/-- 正实数左乘的非严格序判据（中文）：`0 < a` 时 `a * b ≤ a * c ↔ b ≤ c`。

Weak-order criterion for left multiplication by a positive real:
`a * b ≤ a * c ↔ b ≤ c` when `0 < a`. -/
theorem mul_le_mul_left_iff {a b c : ℝ} (ha : 0 < a) : a * b ≤ a * c ↔ b ≤ c :=
  ⟨fun h => le_of_mul_le_mul_left h ha, fun h => mul_le_mul_of_nonneg_left h (le_of_lt ha)⟩

/-- 分式相等的交叉相乘判据（中文）：`b ≠ 0`、`d ≠ 0` 时
`a / b = c / d ↔ a * d = c * b`。

Cross-multiplication criterion for equality of two fractions:
`a / b = c / d ↔ a * d = c * b` when `b ≠ 0` and `d ≠ 0`. -/
theorem div_eq_div_iff' {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h2 := (div_eq_iff hd).mp h.symm
    rw [div_mul_eq_mul_div a b d] at h2
    exact (div_eq_iff hb).mp h2.symm
  · intro h
    rw [eq_comm, div_eq_iff hd, div_mul_eq_mul_div a b d]
    exact eq_comm.mp ((div_eq_iff hb).mpr h)

/-- 正因子分式的符号判据（中文）：`K > 0`、`b ≠ 0` 时
`0 < K * a / b ↔ 0 < a * b`。

Sign criterion for a fraction with a positive prefactor:
`0 < K * a / b ↔ 0 < a * b` when `K > 0` and `b ≠ 0`. -/
theorem mul_div_pos_iff {K a b : ℝ} (hK : 0 < K) (hb : b ≠ 0) :
    0 < K * a / b ↔ 0 < a * b := by
  constructor
  · intro h
    have h2 : K * a / b * b ^ 2 = K * a * b := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hb]
    have h3 : 0 < K * a / b * b ^ 2 := mul_pos h (sq_pos_of_ne_zero hb)
    rw [h2] at h3
    exact (mul_pos_iff_of_pos_left hK).mp (by nlinarith [h3])
  · intro h
    have h3 : 0 < K * (a * b) := mul_pos hK h
    have h2 : K * (a * b) / b ^ 2 = K * a / b := by
      field_simp [sq, hb]
    rw [← h2]
    exact div_pos h3 (sq_pos_of_ne_zero hb)

/-! ## Explicit forms of the two observables -/

/-- 左侧速率的显式分式（中文）：`leftRate B S = V·S/(αL·K + S)`。

Explicit fraction for the left rate: `leftRate B S = V·S/(αL·K + S)`. -/
theorem leftRate_eq (B : MatchedParameterBridge) (S : ℝ) :
    B.leftRate S = B.V * S / (B.αL * B.K + S) := rfl

/-- 右侧速率的显式分式（中文）：`rightRate B S = V·S/(K + αR·S)`。

Explicit fraction for the right rate: `rightRate B S = V·S/(K + αR·S)`. -/
theorem rightRate_eq (B : MatchedParameterBridge) (S : ℝ) :
    B.rightRate S = B.V * S / (B.K + B.αR * S) := rfl

/-- 左侧分母在 `S ≥ 0` 上为正（中文）。

The left denominator is positive on `S ≥ 0`. -/
theorem denominator_pos_left (B : MatchedParameterBridge) {S : ℝ} (hS : 0 ≤ S) :
    0 < B.αL * B.K + S :=
  add_pos_of_pos_of_nonneg (mul_pos B.αL_pos B.K_pos) hS

/-- 右侧分母在 `S ≥ 0` 上为正（中文）。

The right denominator is positive on `S ≥ 0`. -/
theorem denominator_pos_right (B : MatchedParameterBridge) {S : ℝ} (hS : 0 ≤ S) :
    0 < B.K + B.αR * S :=
  add_pos_of_pos_of_nonneg B.K_pos (mul_nonneg (le_of_lt B.αR_pos) hS)

/-- 公共分子在 `S > 0` 时为正（中文）。

The common numerator is positive for `S > 0`. -/
theorem numerator_pos (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    0 < B.V * S := mul_pos B.V_pos hS

/-! ## Pointwise comparison criteria -/

/-- 左速率不超过右速率的判据（中文）：在 `S > 0` 处
`leftRate S ≤ rightRate S ↔ K + αR·S ≤ αL·K + S`。

Criterion `leftRate S ≤ rightRate S ↔ K + αR·S ≤ αL·K + S` at `S > 0`. -/
theorem left_le_right_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S ≤ B.rightRate S ↔ B.K + B.αR * S ≤ B.αL * B.K + S := by
  rw [leftRate_eq, rightRate_eq, div_le_div_iff₀ (denominator_pos_left B (le_of_lt hS))
    (denominator_pos_right B (le_of_lt hS)), mul_le_mul_left_iff (numerator_pos B hS)]

/-- 右速率不超过左速率的判据（中文）：在 `S > 0` 处
`rightRate S ≤ leftRate S ↔ αL·K + S ≤ K + αR·S`。

Criterion `rightRate S ≤ leftRate S ↔ αL·K + S ≤ K + αR·S` at `S > 0`. -/
theorem right_le_left_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.rightRate S ≤ B.leftRate S ↔ B.αL * B.K + S ≤ B.K + B.αR * S := by
  rw [leftRate_eq, rightRate_eq, div_le_div_iff₀ (denominator_pos_right B (le_of_lt hS))
    (denominator_pos_left B (le_of_lt hS)), mul_le_mul_left_iff (numerator_pos B hS)]

/-- 左速率严格小于右速率的判据（中文）：在 `S > 0` 处
`leftRate S < rightRate S ↔ K + αR·S < αL·K + S`。

Criterion `leftRate S < rightRate S ↔ K + αR·S < αL·K + S` at `S > 0`. -/
theorem left_lt_right_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S ↔ B.K + B.αR * S < B.αL * B.K + S := by
  rw [leftRate_eq, rightRate_eq, div_lt_div_iff₀ (denominator_pos_left B (le_of_lt hS))
    (denominator_pos_right B (le_of_lt hS)), mul_lt_mul_left_iff (numerator_pos B hS)]

/-- 两速率相等的分母判据（中文）：在 `S > 0` 处
`leftRate S = rightRate S ↔ K + αR·S = αL·K + S`。

Denominator criterion `leftRate S = rightRate S ↔ K + αR·S = αL·K + S`
at `S > 0`. -/
theorem left_eq_right_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ B.K + B.αR * S = B.αL * B.K + S := by
  rw [le_antisymm_iff, left_le_right_iff B hS, right_le_left_iff B hS]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨le_of_eq h, le_of_eq h.symm⟩

/-! ## Agreement at a single substrate concentration -/

/-- 单点相等判据（中文）：在 `S > 0` 处两速率相等当且仅当
`(αL − 1)·K = (αR − 1)·S`。

Single-point agreement criterion: at `S > 0` the two rates agree iff
`(αL − 1)·K = (αR − 1)·S`. -/
theorem point_agreement_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ (B.αL - 1) * B.K = (B.αR - 1) * S := by
  rw [left_eq_right_iff B hS]
  constructor <;> intro h <;> nlinarith [h]

/-- 半饱和点相等判据（中文）：在 `S = K` 处两速率相等当且仅当 `αL = αR`。

Half-point criterion: the two rates agree at `S = K` iff `αL = αR`. -/
theorem half_point_eq_iff (B : MatchedParameterBridge) :
    (B.leftRate B.K = B.rightRate B.K) ↔ B.αL = B.αR := by
  have h1 := (point_agreement_iff B B.K_pos)
  constructor
  · intro h
    have h2 := h1.mp h
    have h3 : (B.αL - B.αR) * B.K = 0 := by linear_combination h2
    have h4 : B.αL - B.αR = 0 := (mul_eq_zero.mp h3).resolve_right (ne_of_gt B.K_pos)
    exact sub_eq_zero.mp h4
  · intro h
    rw [h1, h]

/-! ## Function identity and the two-point criterion -/

/-- 未抑制重合（中文）：`α = 1` 时两侧速率律都等于共同的 Michaelis–Menten 速率。

Uninhibited coincidence: at `α = 1` both rate laws equal the common
Michaelis–Menten rate. -/
theorem uninhibited_coincidence (V K S : ℝ) :
    COMP.competitiveRate V K S 1 = UNCOMP.uncompetitiveRate V K S 1 ∧
      COMP.competitiveRate V K S 1 = COMP.mmRate V K S := by
  constructor
  · rw [COMP.competitiveRate_one_eq_mmRate, UNCOMP.uncompetitiveRate_one_eq_mmRate]; rfl
  · exact COMP.competitiveRate_one_eq_mmRate V K S

/-- `2K > 0`。`0 < 2 * K`. -/
theorem two_K_pos (B : MatchedParameterBridge) : 0 < 2 * B.K := by nlinarith [B.K_pos]

/-- 两点读数迫使两因子为 1（中文）：若在 `S = K` 与 `S = 2K` 处两速率都相等，
则 `αL = 1 ∧ αR = 1`。

Two exact readings force the factors: equality at both `S = K` and `S = 2K`
implies `αL = 1 ∧ αR = 1`. -/
theorem factors_eq_one_of_two_points (B : MatchedParameterBridge)
    (h1 : B.leftRate B.K = B.rightRate B.K)
    (h2 : B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) :
    B.αL = 1 ∧ B.αR = 1 := by
  have e1 := (point_agreement_iff B B.K_pos).mp h1
  have e2 := (point_agreement_iff B (two_K_pos B)).mp h2
  have hR0 : (B.αR - 1) * B.K = 0 := by nlinarith [e1, e2]
  have hR : B.αR - 1 = 0 := (mul_eq_zero.mp hR0).resolve_right (ne_of_gt B.K_pos)
  rw [hR] at e1
  have hL0 : (B.αL - 1) * B.K = 0 := by simpa using e1
  have hL : B.αL - 1 = 0 := (mul_eq_zero.mp hL0).resolve_right (ne_of_gt B.K_pos)
  exact ⟨sub_eq_zero.mp hL, sub_eq_zero.mp hR⟩

/-- 精确可区分性判据（中文）：在 `S ≥ 0` 上两速率函数恒等当且仅当
`αL = 1 ∧ αR = 1`。

Exact distinguishability criterion: the two rate functions are identical on
`S ≥ 0` iff `αL = 1 ∧ αR = 1`. -/
theorem agreement_iff (B : MatchedParameterBridge) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔ (B.αL = 1 ∧ B.αR = 1) := by
  constructor
  · intro h
    exact factors_eq_one_of_two_points B (h B.K (le_of_lt B.K_pos))
      (h (2 * B.K) (le_of_lt (two_K_pos B)))
  · intro h S _
    obtain ⟨hL, hR⟩ := h
    show COMP.competitiveRate B.V B.K S B.αL = UNCOMP.uncompetitiveRate B.V B.K S B.αR
    rw [hL, hR]
    exact (uninhibited_coincidence B.V B.K S).1

/-- 两点判据（中文）：`S = K` 与 `S = 2K` 两处同时相等当且仅当
`αL = 1 ∧ αR = 1`。

Two-point criterion: equality at `S = K` and `S = 2K` iff `αL = 1 ∧ αR = 1`. -/
theorem two_point_iff (B : MatchedParameterBridge) :
    (B.leftRate B.K = B.rightRate B.K ∧
      B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) ↔
        (B.αL = 1 ∧ B.αR = 1) :=
  ⟨fun h => factors_eq_one_of_two_points B h.1 h.2,
   fun h => ⟨(agreement_iff B).mpr h B.K (le_of_lt B.K_pos),
     (agreement_iff B).mpr h (2 * B.K) (le_of_lt (two_K_pos B))⟩⟩

/-! ## Order: general criterion, matched-factor crossing, factor bound -/

/-- 一般序判据（中文）：在 `S > 0` 处 `leftRate S < rightRate S` 当且仅当
`(αR − 1)·S < (αL − 1)·K`。

General order criterion: `leftRate S < rightRate S ↔ (αR − 1)·S < (αL − 1)·K`
at `S > 0`. -/
theorem point_order_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S ↔ (B.αR - 1) * S < (B.αL - 1) * B.K := by
  rw [left_lt_right_iff B hS]
  constructor <;> intro h <;> nlinarith [h]

/-- 匹配因子下的下方判据（中文）：`αL = αR > 1` 时
`leftRate S < rightRate S ↔ S < K`。

Below-the-crossing criterion: for a matched factor `α > 1`,
`leftRate S < rightRate S ↔ S < K`. -/
theorem matched_lt_iff (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S ↔ S < B.K := by
  rw [point_order_iff B hS, hmatch]
  constructor <;> intro h <;> nlinarith [h]

/-- 匹配因子下的上方判据（中文）：`αL = αR > 1` 时
`rightRate S < leftRate S ↔ K < S`。

Above-the-crossing criterion: for a matched factor `α > 1`,
`rightRate S < leftRate S ↔ K < S`. -/
theorem matched_gt_iff (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) {S : ℝ} (hS : 0 < S) :
    B.rightRate S < B.leftRate S ↔ B.K < S := by
  rw [← not_le, left_le_right_iff B hS, ← hmatch]
  constructor <;> intro h <;> nlinarith [h]

/-- 左速率在 `S = K` 处的值（中文）：`leftRate K = V/(1 + αL)`。

Value of the left rate at `S = K`: `leftRate K = V/(1 + αL)`. -/
theorem leftRate_at_K (B : MatchedParameterBridge) :
    B.leftRate B.K = B.V / (1 + B.αL) := by
  have hd : 0 < B.αL * B.K + B.K := by nlinarith [mul_pos B.αL_pos B.K_pos, B.K_pos]
  have hd' : 0 < 1 + B.αL := by linarith [B.αL_pos]
  rw [leftRate_eq, le_antisymm_iff, div_le_div_iff₀ hd hd', div_le_div_iff₀ hd' hd]
  constructor <;> (apply le_of_sub_nonneg; nlinarith)

/-- 右速率在 `S = K` 处的值（中文）：`rightRate K = V/(1 + αR)`。

Value of the right rate at `S = K`: `rightRate K = V/(1 + αR)`. -/
theorem rightRate_at_K (B : MatchedParameterBridge) :
    B.rightRate B.K = B.V / (1 + B.αR) := by
  have hd : 0 < B.K + B.αR * B.K := by nlinarith [mul_pos B.αR_pos B.K_pos, B.K_pos]
  have hd' : 0 < 1 + B.αR := by linarith [B.αR_pos]
  rw [rightRate_eq, le_antisymm_iff, div_le_div_iff₀ hd hd', div_le_div_iff₀ hd' hd]
  constructor <;> (apply le_of_sub_nonneg; nlinarith)

/-- 匹配因子下的因子界（中文）：`αL = αR > 1`、`S > 0` 时
`rightRate S / αL < leftRate S < αL * rightRate S`，即两条预言相差不超过因子 `α`。

Factor bound at a matched factor: for `α > 1` and `S > 0`,
`rightRate S / αL < leftRate S < αL * rightRate S`; the two predictions differ
by less than the factor `α`. -/
theorem matched_factor_bound (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) {S : ℝ} (hS : 0 < S) :
    B.rightRate S / B.αL < B.leftRate S ∧ B.leftRate S < B.αL * B.rightRate S := by
  have hd1 := denominator_pos_left B (le_of_lt hS)
  have hd2 := denominator_pos_right B (le_of_lt hS)
  have hn := numerator_pos B hS
  have hsq : 0 < B.αL ^ 2 - 1 := by nlinarith [hα]
  constructor
  · rw [leftRate_eq, rightRate_eq, div_div, div_lt_div_iff₀ (mul_pos hd2 B.αL_pos) hd1, ← hmatch]
    have hform : B.V * S * ((B.K + B.αL * S) * B.αL) =
        B.V * S * (B.αL * B.K + B.αL ^ 2 * S) := by ring
    rw [hform, mul_lt_mul_left_iff hn]
    have : 0 < (B.αL ^ 2 - 1) * S := mul_pos hsq hS
    nlinarith [this]
  · rw [leftRate_eq, rightRate_eq, ← mul_div_assoc, div_lt_div_iff₀ hd1 hd2, ← hmatch]
    have hform : B.αL * (B.V * S) * (B.αL * B.K + S) =
        B.V * S * (B.αL * (B.αL * B.K + S)) := by ring
    rw [hform, mul_lt_mul_left_iff hn]
    have : 0 < (B.αL ^ 2 - 1) * B.K := mul_pos hsq B.K_pos
    nlinarith [this]

/-! ## The unique crossing point -/

/-- 唯一交点（中文）：若 `αR ≠ 1`，则在 `S > 0` 处两速率相等当且仅当
`S = K·(αL − 1)/(αR − 1)`。

Unique crossing point: if `αR ≠ 1`, then at `S > 0` the two rates agree iff
`S = K·(αL − 1)/(αR − 1)`. -/
theorem crossing_point_iff (B : MatchedParameterBridge) (hR : B.αR ≠ 1) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ S = B.K * (B.αL - 1) / (B.αR - 1) := by
  have hR' : B.αR - 1 ≠ 0 := sub_ne_zero.mpr hR
  rw [point_agreement_iff B hS]
  constructor
  · intro h
    have key : B.K * (B.αL - 1) / (B.αR - 1) = S := (div_eq_iff hR').mpr (by linear_combination h)
    exact key.symm
  · intro h
    have key : B.K * (B.αL - 1) / (B.αR - 1) = S := h.symm
    have := (div_eq_iff hR').mp key
    linear_combination this

/-- 交点为正的判据（中文）：若 `αR ≠ 1`，则交点 `S* = K·(αL − 1)/(αR − 1) > 0`
当且仅当 `(αL − 1)·(αR − 1) > 0`。

Positivity of the crossing point: if `αR ≠ 1`, then `S* > 0` iff
`(αL − 1)·(αR − 1) > 0`. -/
theorem crossing_point_pos_iff (B : MatchedParameterBridge) (hR : B.αR ≠ 1) :
    0 < B.K * (B.αL - 1) / (B.αR - 1) ↔ 0 < (B.αL - 1) * (B.αR - 1) :=
  mul_div_pos_iff B.K_pos (sub_ne_zero.mpr hR)

/-- 同侧判据（中文）：`(αL − 1)·(αR − 1) > 0` 当且仅当两个因子同时大于 1
或同时小于 1。

Same-side criterion: `(αL − 1)·(αR − 1) > 0` iff both factors are above `1`
or both are below `1`. -/
theorem crossing_point_pos_iff' (B : MatchedParameterBridge) :
    0 < (B.αL - 1) * (B.αR - 1) ↔
      (1 < B.αL ∧ 1 < B.αR) ∨ (B.αL < 1 ∧ B.αR < 1) := by
  rw [mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-! ## Shared mixed-inhibition parent and family coincidence -/

/-- 两侧混合抑制母律是同一公式（中文）：`COMP.mixedRate` 与 `UNCOMP.mixedRate`
逐点相等。

The two mixed-inhibition parent laws are the same formula. -/
theorem mixedRate_agreement (V K S α β : ℝ) :
    COMP.mixedRate V K S α β = UNCOMP.mixedRate V K S α β := rfl

/-- 两侧 Michaelis–Menten 速率是同一公式（中文）。

The two Michaelis–Menten rate forms are the same formula. -/
theorem mmRate_agreement (V K S : ℝ) : COMP.mmRate V K S = UNCOMP.mmRate V K S := rfl

/-- 左端是母律的 `β = 1` 切片（中文）。

The left law is the `β = 1` slice of the parent law. -/
theorem competitive_slice (V K S α : ℝ) :
    COMP.competitiveRate V K S α = COMP.mixedRate V K S α 1 :=
  COMP.competitiveRate_eq_mixedRate V K S α

/-- 右端是母律的 `α = 1` 切片（中文）。

The right law is the `α = 1` slice of the parent law. -/
theorem uncompetitive_slice (V K S α : ℝ) :
    UNCOMP.uncompetitiveRate V K S α = UNCOMP.mixedRate V K S 1 α :=
  UNCOMP.uncompetitiveRate_eq_mixedRate V K S α

/-- 两条切片仅在未抑制点相交（中文）：母律的 `β = 1` 切片与 `α = 1` 切片
在 `S ≥ 0` 上恒等当且仅当两个因子都为 `1`。

The two slices of the parent law meet only at the uninhibited point: the
`β = 1` slice and the `α = 1` slice are identical on `S ≥ 0` iff both factors
equal `1`. -/
theorem slices_agree_iff_uninhibited {V K αL αR : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hL : 0 < αL) (hR : 0 < αR) :
    (∀ S : ℝ, 0 ≤ S → COMP.mixedRate V K S αL 1 = UNCOMP.mixedRate V K S 1 αR) ↔
      (αL = 1 ∧ αR = 1) := by
  have hopq (S : ℝ) (hS : 0 ≤ S)
      (h : (⟨V, K, αL, αR, hV, hK, hL, hR⟩ : MatchedParameterBridge).leftRate S =
        (⟨V, K, αL, αR, hV, hK, hL, hR⟩ : MatchedParameterBridge).rightRate S) :
      COMP.mixedRate V K S αL 1 = UNCOMP.mixedRate V K S 1 αR :=
    (competitive_slice V K S αL).symm.trans (h.trans (uncompetitive_slice V K S αR))
  constructor
  · intro h
    refine (agreement_iff ⟨V, K, αL, αR, hV, hK, hL, hR⟩).mp ?_
    intro S hS
    exact (competitive_slice V K S αL).trans ((h S hS).trans (uncompetitive_slice V K S αR).symm)
  · intro h S hS
    exact hopq S hS ((agreement_iff ⟨V, K, αL, αR, hV, hK, hL, hR⟩).mpr h S hS)

/-- 族层面重写（反竞争 → 竞争 `α = 1`，`V ↦ V/α`、`K ↦ K/α`，中文）。

Family-level rewrite (uncompetitive → competitive `α = 1`, `V ↦ V/α`,
`K ↦ K/α`). -/
theorem uncompetitive_eq_competitive_one (V K S α : ℝ) (hα : α ≠ 0) :
    UNCOMP.uncompetitiveRate V K S α = COMP.competitiveRate (V / α) (K / α) S 1 := by
  rw [UNCOMP.uncompetitiveRate_eq_mmRate V K S α hα, UNCOMP.apparentVmax_eq,
    UNCOMP.apparentKm_eq, COMP.competitiveRate_one_eq_mmRate]
  rfl

/-- 族层面重写（竞争 → 反竞争 `α = 1`，`K ↦ αK`，中文）。

Family-level rewrite (competitive → uncompetitive `α = 1`, `K ↦ αK`). -/
theorem competitive_eq_uncompetitive_one (V K S α : ℝ) :
    COMP.competitiveRate V K S α = UNCOMP.uncompetitiveRate V (α * K) S 1 := by
  rw [UNCOMP.uncompetitiveRate_one_eq_mmRate]
  rfl

/-! ## Apparent-parameter geometry -/

/-- 左侧表观参数对（中文）：`(V, αL·K)`。

Left apparent pair `(V, αL·K)`. -/
theorem left_apparent_pair (B : MatchedParameterBridge) :
    B.leftApparentVmax = B.V ∧ B.leftApparentKm = B.αL * B.K :=
  ⟨COMP.apparentVmax_one B.V, COMP.apparentKm_one B.K B.αL⟩

/-- 右侧表观参数对（中文）：`(V/αR, K/αR)`。

Right apparent pair `(V/αR, K/αR)`. -/
theorem right_apparent_pair (B : MatchedParameterBridge) :
    B.rightApparentVmax = B.V / B.αR ∧ B.rightApparentKm = B.K / B.αR :=
  ⟨UNCOMP.apparentVmax_eq B.V B.αR, UNCOMP.apparentKm_eq B.K B.αR⟩

/-- 右侧表观参数比不变（中文）：`V/α` 与 `K/α` 之比恒为 `V/K`，与 `α` 无关；
这正是卡片“按同一因子降低”的不变量表述。

The right apparent ratio is invariant: `(V/α)/(K/α) = V/K` for every `α`,
which is the invariant form of the card's "reduced by the same factor". -/
theorem right_apparent_ratio {V K α : ℝ} (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    UNCOMP.apparentVmax V α / UNCOMP.apparentKm K 1 α = V / K := by
  have h := UNCOMP.apparent_parameters_ratio_eq hV hK hα
  rw [div_eq_div_iff' (ne_of_gt hV) (ne_of_gt hK)] at h
  rw [div_eq_div_iff' (ne_of_gt (UNCOMP.apparentKm_pos hK hα)) (ne_of_gt hK)]
  linear_combination h

/-- 左侧表观参数比（中文）：`V` 与 `αK` 之比为 `V/(αK)`，随 `α` 减小。

Left apparent ratio: `V/(αK) = (V/K)/α`, decreasing in `α`. -/
theorem left_apparent_ratio (V K α : ℝ) :
    COMP.apparentVmax V 1 / COMP.apparentKm K α 1 = V / (α * K) := by
  rw [COMP.apparentVmax_one, COMP.apparentKm_one]

/-- 匹配因子下的表观参数缩放（中文）：`αL = αR = α` 时左表观对是右表观对的
`(α, α²)` 倍。

Apparent-parameter scaling at a matched factor: for `αL = αR = α` the left
apparent pair is `(α, α²)` times the right apparent pair. -/
theorem matched_apparent_scale (B : MatchedParameterBridge) (hmatch : B.αL = B.αR) :
    B.leftApparentVmax = B.αR * B.rightApparentVmax ∧
      B.leftApparentKm = B.αR ^ 2 * B.rightApparentKm := by
  obtain ⟨h1, h2⟩ := left_apparent_pair B
  obtain ⟨h3, h4⟩ := right_apparent_pair B
  rw [h1, h2, h3, h4, hmatch]
  constructor
  · field_simp [ne_of_gt B.αR_pos]
  · field_simp [ne_of_gt B.αR_pos]

/-- 表观参数对相重的判据（中文）：匹配因子下两侧表观参数对相等当且仅当 `α = 1`。

Apparent-pair criterion: at a matched factor the two apparent pairs agree
iff `α = 1`. -/
theorem apparent_pairs_iff {V K α : ℝ} (hV : 0 < V) (hα : 0 < α) :
    (COMP.apparentVmax V 1 = UNCOMP.apparentVmax V α ∧
      COMP.apparentKm K α 1 = UNCOMP.apparentKm K 1 α) ↔ α = 1 := by
  rw [COMP.apparentVmax_one, UNCOMP.apparentVmax_eq, COMP.apparentKm_one, UNCOMP.apparentKm_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have := (div_eq_iff (ne_of_gt hα)).mp h1.symm
    nlinarith
  · rintro rfl
    simp

/-- 表观 Michaelis 常数互为倒数形变（中文）：`α ≠ 0` 时
`(αK)·(K/α) = K²`，即未抑制常数 `K` 是两侧表观 `K_m` 的几何平均。

The apparent Michaelis constants are reciprocal deformations of `K`:
`(αK)·(K/α) = K²` for `α ≠ 0`, so `K` is the geometric mean of the two
apparent constants. -/
theorem apparent_Km_product {K α : ℝ} (hα : α ≠ 0) :
    COMP.apparentKm K α 1 * UNCOMP.apparentKm K 1 α = K ^ 2 := by
  rw [COMP.apparentKm_one, UNCOMP.apparentKm_eq, sq]
  field_simp [hα]

/-- 交点位于两个半饱和点之间（中文）：`αL = αR > 1` 时
`K/αR < K < αL·K`。

The crossing point lies strictly between the two half-saturation points:
for a matched factor `α > 1`, `K/αR < K < αL·K`. -/
theorem matched_crossing_between_half_points (B : MatchedParameterBridge)
    (hmatch : B.αL = B.αR) (hα : 1 < B.αL) :
    B.rightApparentKm < B.K ∧ B.K < B.leftApparentKm := by
  have hαR : 1 < B.αR := hmatch ▸ hα
  have h5 := COMP.apparentKm_strictMono_alpha (K := B.K) B.K_pos zero_lt_one hα
  rw [show COMP.apparentKm B.K 1 1 = B.K by simp [COMP.apparentKm]] at h5
  show UNCOMP.apparentKm B.K 1 B.αR < B.K ∧ B.K < COMP.apparentKm B.K B.αL 1
  exact ⟨UNCOMP.apparentKm_lt_K_of_one_lt B.K_pos hαR, h5⟩

/-! ## Reciprocal (Lineweaver–Burk) symmetry at a matched factor -/

/-- 归一化倒数形式（中文）：令 `t = K/S`，则
`V/v_C = α·t + 1` 而 `V/v_U = t + α`：竞争性抑制把（归一化 Lineweaver–Burk
直线的）斜率乘以 `α`，反竞争性抑制把截距乘以 `α`。

Normalized reciprocal forms: with `t = K/S`, `V/v_C = α·t + 1` and
`V/v_U = t + α`; competitive inhibition multiplies the slope of the normalized
Lineweaver–Burk line by `α`, uncompetitive inhibition multiplies its intercept
by `α`. -/
theorem normalized_reciprocal {V K S α : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) :
    V / COMP.competitiveRate V K S α = α * (K / S) + 1 ∧
      V / UNCOMP.uncompetitiveRate V K S α = K / S + α := by
  have e1 : V / (V * S / (α * K + S)) = α * (K / S) + 1 := by
    have hd : 0 < α * K + S := add_pos_of_pos_of_nonneg (mul_pos hα hK) (le_of_lt hS)
    have hn : 0 < V * S := mul_pos hV hS
    field_simp [ne_of_gt hd, ne_of_gt hn, ne_of_gt hS, ne_of_gt hV]
  have e2 : V / (V * S / (K + α * S)) = K / S + α := by
    have hd : 0 < K + α * S :=
      add_pos_of_pos_of_nonneg hK (mul_nonneg (le_of_lt hα) (le_of_lt hS))
    have hn : 0 < V * S := mul_pos hV hS
    field_simp [ne_of_gt hd, ne_of_gt hn, ne_of_gt hS, ne_of_gt hV]
  exact ⟨e1, e2⟩

/-- 倒数对称性（中文）：匹配因子 `α` 下
`1/v_C + 1/v_U = (1 + α)/v_MM`，即两速率的调和平均是未抑制 Michaelis–Menten
速率的 `2/(1 + α)` 倍。

Reciprocal symmetry: at a matched factor `α`,
`1/v_C + 1/v_U = (1 + α)/v_MM`, i.e. the harmonic mean of the two rates is
`2/(1 + α)` times the uninhibited Michaelis–Menten rate. -/
theorem reciprocal_symmetry {V K S α : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) :
    1 / COMP.competitiveRate V K S α + 1 / UNCOMP.uncompetitiveRate V K S α
      = (1 + α) / COMP.mmRate V K S := by
  have key : 1 / (V * S / (α * K + S)) + 1 / (V * S / (K + α * S))
      = (1 + α) / (V * S / (K + S)) := by
    have h1 : 0 < V * S / (α * K + S) :=
      div_pos (mul_pos hV hS) (add_pos_of_pos_of_nonneg (mul_pos hα hK) (le_of_lt hS))
    have h2 : 0 < V * S / (K + α * S) :=
      div_pos (mul_pos hV hS)
        (add_pos_of_pos_of_nonneg hK (mul_nonneg (le_of_lt hα) (le_of_lt hS)))
    have h3 : 0 < V * S / (K + S) :=
      div_pos (mul_pos hV hS) (add_pos hK hS)
    field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
    ring
  exact key

/-! ## Common inhibitory effect -/

/-- 共同抑制效应（中文）：匹配因子 `α > 1` 时两条速率曲线在 `S > 0` 上都严格
低于共同的未抑制 Michaelis–Menten 速率。

Common inhibitory effect: for a matched factor `α > 1`, both rate curves lie
strictly below the common uninhibited Michaelis–Menten rate on `S > 0`. -/
theorem both_below_uninhibited (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.uninhibitedRate S ∧ B.rightRate S < B.uninhibitedRate S := by
  have hαR : 1 < B.αR := hmatch ▸ hα
  exact ⟨COMP.inhibited_rate_lt_uninhibited_mm B.V_pos B.K_pos hS hα,
    UNCOMP.inhibited_rate_lt_uninhibited_mm B.V_pos B.K_pos hS hαR⟩

/-! ## Mechanism-level transfer -/

/-- 由两个机制携带的桥（中文）：共享参数取自竞争性机制 `M`
（`V := M.Vmax`、`K := M.Ks`），两个抑制因子取各机制自己的 `alpha`。
“同一酶”条件 `M.Vmax = N.Vmax`、`M.Ks = N.Ks` 是转移定理
`mechanism_point_agreement` 的假设，而不是本构造器的字段。

Bridge carried by a competitive mechanism `M` and an uncompetitive mechanism
`N`: the shared parameters are taken from `M` (`V := M.Vmax`, `K := M.Ks`),
the two inhibition factors are the mechanisms' own `alpha` values.  The
shared-enzyme condition `M.Vmax = N.Vmax`, `M.Ks = N.Ks` is a hypothesis of the
transfer theorem `mechanism_point_agreement`, not of this constructor. -/
noncomputable def MatchedParameterBridge.ofMechanisms (M : COMP.RapidEquilibrium)
    (N : UNCOMP.RapidEquilibrium) : MatchedParameterBridge where
  V := M.Vmax
  K := M.Ks
  αL := M.alpha
  αR := N.alpha
  V_pos := M.Vmax_pos
  K_pos := M.Ks_pos
  αL_pos := M.alpha_pos
  αR_pos := N.alpha_pos

/-- 机制级转移（中文）：若两个机制共享 `Vmax` 与 `K_s`，则在 `S > 0` 处
`M.rate S = N.rate S` 当且仅当 `(I_M/K_i^M)·K_s = (I_N/K_i^N)·S`。这里
`α − 1 = I/K_i` 是两侧机制各自接受的快速平衡识别，交点为
`S* = K_s·(I_M/K_i^M)/(I_N/K_i^N)`。

Mechanism-level transfer: if the two mechanisms share `Vmax` and `K_s`, then
at `S > 0`, `M.rate S = N.rate S` iff `(I_M/K_i^M)·K_s = (I_N/K_i^N)·S`.
Here `α − 1 = I/K_i` is each side's accepted rapid-equilibrium identification,
and the crossing point is `S* = K_s·(I_M/K_i^M)/(I_N/K_i^N)`. -/
theorem mechanism_point_agreement (M : COMP.RapidEquilibrium) (N : UNCOMP.RapidEquilibrium)
    (hV : M.Vmax = N.Vmax) (hK : M.Ks = N.Ks) {S : ℝ} (hS : 0 < S) :
    M.rate S = N.rate S ↔ (M.I / M.Ki) * M.Ks = (N.I / N.Ki) * S := by
  have hM : M.rate S = COMP.competitiveRate M.Vmax M.Ks S M.alpha :=
    M.rate_eq_competitiveRate S (le_of_lt hS)
  have hN : N.rate S = UNCOMP.uncompetitiveRate N.Vmax N.Ks S N.alpha :=
    N.rate_eq_uncompetitiveRate S (le_of_lt hS)
  have h' : COMP.competitiveRate M.Vmax M.Ks S M.alpha =
        UNCOMP.uncompetitiveRate M.Vmax M.Ks S N.alpha ↔
      (M.alpha - 1) * M.Ks = (N.alpha - 1) * S :=
    point_agreement_iff (MatchedParameterBridge.ofMechanisms M N) hS
  rw [hM, hN, ← hV, ← hK, h']
  unfold COMP.RapidEquilibrium.alpha UNCOMP.RapidEquilibrium.alpha COMP.alphaOfInhibitor
  constructor <;> intro h <;> nlinarith [h]

/-! ## Card-level anchors -/

/-- 左端卡片主定理在桥上的实例（中文）：`leftRate` 满足左卡片主声明
`COMP.competitive_inhibition_law` 的速率律、表观参数与上界条款。

The left card's primary statement on the bridge: `leftRate` satisfies the
rate-law, apparent-parameter and upper-bound clauses of
`COMP.competitive_inhibition_law`. -/
theorem card_primary_left (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.V * S / (B.αL * B.K + S) ∧ B.leftApparentVmax = B.V ∧
      B.leftApparentKm = B.αL * B.K ∧ B.leftRate S < B.V := by
  obtain ⟨_, h2, _, h4, h5, h6, _⟩ :=
    COMP.competitive_inhibition_law B.V_pos B.K_pos hS B.αL_pos
  exact ⟨h2, h4, h5, h6⟩

/-- 右端卡片主定理在桥上的实例（中文）：`rightRate` 满足右卡片主声明
`UNCOMP.uncompetitive_inhibition_law` 的速率律、表观参数与上界条款。

The right card's primary statement on the bridge: `rightRate` satisfies the
rate-law, apparent-parameter and upper-bound clauses of
`UNCOMP.uncompetitive_inhibition_law`. -/
theorem card_primary_right (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.rightRate S = B.V * S / (B.K + B.αR * S) ∧ B.rightApparentVmax = B.V / B.αR ∧
      B.rightApparentKm = B.K / B.αR ∧ B.rightRate S < B.rightApparentVmax := by
  obtain ⟨_, h2, _, h4, h5, h6, _⟩ :=
    UNCOMP.uncompetitive_inhibition_law B.V_pos B.K_pos hS B.αR_pos
  exact ⟨h2, h4, h5, h6⟩

end ChemRelation
