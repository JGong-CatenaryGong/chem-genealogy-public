/-
  ChemRelation — proof hub for the relation between TH-000019 Noncompetitive
  Inhibition (namespace `NCOMP`) and TH-000022 Uncompetitive Inhibition
  (namespace `UNCOMP`).

  On the matched-parameter bridge the two card-level rate observables are

      leftRate  B S = (V/αN)·S/(K + S) = V·S / (αN·(K + S)),
      rightRate B S = V·S/(K + αU·S),

  with `V > 0`, `K > 0`, `αN > 0`, `αU > 0`.  Both have the same positive
  numerator `V·S` for `S > 0`, so every pointwise comparison of the two rates
  reduces to a comparison of the two denominators `αN·(K + S)` and `K + αU·S`.
  All comparison criteria below are derived from that single observation:

  * equality at one point `S > 0`  ⟺  `(αN − 1)·K = (αU − αN)·S`;
  * identity on `S ≥ 0`            ⟺  `αN = 1 ∧ αU = 1`;
  * two readings at `S = K`, `2K`  ⟺  `αN = 1 ∧ αU = 1`;
  * `leftRate S < rightRate S`     ⟺  `(αN − 1)·K > (αU − αN)·S`;
  * at a matched factor `α > 1`, `leftRate S < rightRate S` for every `S > 0`,
    the two curves share the same asymptote `V/α` and the same value `0` at
    `S = 0`, and `left < right < uninhibited`.

  Module map / 模块内容:
  * real-algebra helpers, explicit forms of the observables;
  * pointwise comparison criteria and the single-point agreement criterion;
  * function identity, the two-point criterion;
  * the unique crossing point;
  * matched-factor separation, scaling, values at `K`, and the common
    asymptote;
  * the shared mixed-inhibition parent and the family coincidence;
  * apparent-parameter geometry;
  * the mechanism-level transfer and the law realisation;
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

/-- 左侧速率的显式分式（中文）：`leftRate B S = V·S/(αN·(K + S))`。

Explicit fraction for the left rate:
`leftRate B S = V·S/(αN·(K + S))`. -/
theorem leftRate_eq (B : MatchedParameterBridge) (S : ℝ) :
    B.leftRate S = B.V * S / (B.αN * (B.K + S)) := by
  unfold MatchedParameterBridge.leftRate NCOMP.noncompetitiveRate
  rw [div_mul_eq_mul_div, div_div]

/-- 右侧速率的显式分式（中文）：`rightRate B S = V·S/(K + αU·S)`。

Explicit fraction for the right rate:
`rightRate B S = V·S/(K + αU·S)`. -/
theorem rightRate_eq (B : MatchedParameterBridge) (S : ℝ) :
    B.rightRate S = B.V * S / (B.K + B.αU * S) := rfl

/-- 左侧分母在 `S ≥ 0` 上为正（中文）。
The left denominator is positive on `S ≥ 0`. -/
theorem denominator_pos_left (B : MatchedParameterBridge) {S : ℝ} (hS : 0 ≤ S) :
    0 < B.αN * (B.K + S) :=
  mul_pos B.αN_pos (add_pos_of_pos_of_nonneg B.K_pos hS)

/-- 右侧分母在 `S ≥ 0` 上为正（中文）。
The right denominator is positive on `S ≥ 0`. -/
theorem denominator_pos_right (B : MatchedParameterBridge) {S : ℝ} (hS : 0 ≤ S) :
    0 < B.K + B.αU * S :=
  add_pos_of_pos_of_nonneg B.K_pos (mul_nonneg (le_of_lt B.αU_pos) hS)

/-- 公共分子在 `S > 0` 时为正（中文）。
The common numerator is positive for `S > 0`. -/
theorem numerator_pos (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    0 < B.V * S := mul_pos B.V_pos hS

/-! ## Pointwise comparison criteria -/

/-- 左速率不超过右速率的判据（中文）：在 `S > 0` 处
`leftRate S ≤ rightRate S ↔ K + αU·S ≤ αN·(K + S)`。

Criterion `leftRate S ≤ rightRate S ↔ K + αU·S ≤ αN·(K + S)` at `S > 0`. -/
theorem left_le_right_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S ≤ B.rightRate S ↔ B.K + B.αU * S ≤ B.αN * (B.K + S) := by
  rw [leftRate_eq, rightRate_eq,
    div_le_div_iff₀ (denominator_pos_left B (le_of_lt hS))
      (denominator_pos_right B (le_of_lt hS)),
    mul_le_mul_left_iff (numerator_pos B hS)]

/-- 右速率不超过左速率的判据（中文）：在 `S > 0` 处
`rightRate S ≤ leftRate S ↔ αN·(K + S) ≤ K + αU·S`。

Criterion `rightRate S ≤ leftRate S ↔ αN·(K + S) ≤ K + αU·S` at `S > 0`. -/
theorem right_le_left_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.rightRate S ≤ B.leftRate S ↔ B.αN * (B.K + S) ≤ B.K + B.αU * S := by
  rw [leftRate_eq, rightRate_eq,
    div_le_div_iff₀ (denominator_pos_right B (le_of_lt hS))
      (denominator_pos_left B (le_of_lt hS)),
    mul_le_mul_left_iff (numerator_pos B hS)]

/-- 左速率严格小于右速率的判据（中文）：在 `S > 0` 处
`leftRate S < rightRate S ↔ K + αU·S < αN·(K + S)`。

Criterion `leftRate S < rightRate S ↔ K + αU·S < αN·(K + S)` at `S > 0`. -/
theorem left_lt_right_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S ↔ B.K + B.αU * S < B.αN * (B.K + S) := by
  rw [leftRate_eq, rightRate_eq,
    div_lt_div_iff₀ (denominator_pos_left B (le_of_lt hS))
      (denominator_pos_right B (le_of_lt hS)),
    mul_lt_mul_left_iff (numerator_pos B hS)]

/-- 两速率相等的分母判据（中文）：在 `S > 0` 处
`leftRate S = rightRate S ↔ K + αU·S = αN·(K + S)`。

Denominator criterion `leftRate S = rightRate S ↔ K + αU·S = αN·(K + S)`
at `S > 0`. -/
theorem left_eq_right_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ B.K + B.αU * S = B.αN * (B.K + S) := by
  rw [le_antisymm_iff, left_le_right_iff B hS, right_le_left_iff B hS]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨le_of_eq h, le_of_eq h.symm⟩

/-! ## Agreement at a single substrate concentration -/

/-- 单点相等判据（中文）：在 `S > 0` 处两速率相等当且仅当
`(αN − 1)·K = (αU − αN)·S`。

Single-point agreement criterion: at `S > 0` the two rates agree iff
`(αN − 1)·K = (αU − αN)·S`. -/
theorem point_agreement_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ (B.αN - 1) * B.K = (B.αU - B.αN) * S := by
  rw [left_eq_right_iff B hS]
  constructor <;> intro h <;> nlinarith [h]

/-- 半饱和点处的相等判据（中文）：在 `S = K` 处两速率相等当且仅当
`αU = 2·αN − 1`。

Half-point agreement criterion: the two rates agree at `S = K` iff
`αU = 2·αN − 1`. -/
theorem half_point_eq_iff (B : MatchedParameterBridge) :
    (B.leftRate B.K = B.rightRate B.K) ↔ B.αU = 2 * B.αN - 1 := by
  have h := point_agreement_iff B B.K_pos
  constructor
  · intro hEq
    have h' : (B.αN - 1) * B.K = (B.αU - B.αN) * B.K := h.mp hEq
    have h2 : B.αN - 1 = B.αU - B.αN :=
      mul_right_cancel₀ (ne_of_gt B.K_pos) h'
    linarith
  · intro hEq
    apply h.mpr
    have h2 : B.αN - 1 = B.αU - B.αN := by linarith
    rw [h2]

/-! ## Function identity and the two-point criterion -/

/-- 未抑制重合（中文）：`α = 1` 时两侧速率律都等于共同的 Michaelis–Menten 速率。

Uninhibited coincidence: at `α = 1` both rate laws equal the common
Michaelis–Menten rate. -/
theorem uninhibited_coincidence (V K S : ℝ) :
    NCOMP.noncompetitiveRate V K S 1 = UNCOMP.uncompetitiveRate V K S 1 ∧
      NCOMP.noncompetitiveRate V K S 1 = NCOMP.mmRate V K S := by
  constructor
  · unfold NCOMP.noncompetitiveRate UNCOMP.uncompetitiveRate
    norm_num
  · unfold NCOMP.noncompetitiveRate NCOMP.mmRate
    norm_num

/-- `2K > 0`。`0 < 2 * K`. -/
theorem two_K_pos (B : MatchedParameterBridge) : 0 < 2 * B.K := by nlinarith [B.K_pos]

/-- 两点读数迫使两因子为 1（中文）：若在 `S = K` 与 `S = 2K` 处两速率都相等，
则 `αN = 1 ∧ αU = 1`。

Two exact readings force the factors: equality at both `S = K` and `S = 2K`
implies `αN = 1 ∧ αU = 1`. -/
theorem factors_eq_one_of_two_points (B : MatchedParameterBridge)
    (h1 : B.leftRate B.K = B.rightRate B.K)
    (h2 : B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) :
    B.αN = 1 ∧ B.αU = 1 := by
  have e1 := (point_agreement_iff B B.K_pos).mp h1
  have e2 := (point_agreement_iff B (two_K_pos B)).mp h2
  have hU0 : (B.αU - B.αN) * B.K = 0 := by nlinarith [e1, e2]
  have hU : B.αU - B.αN = 0 := (mul_eq_zero.mp hU0).resolve_right (ne_of_gt B.K_pos)
  have hN0 : (B.αN - 1) * B.K = 0 := by
    rw [show B.αU - B.αN = 0 from hU] at e1
    simpa using e1
  have hN : B.αN - 1 = 0 := (mul_eq_zero.mp hN0).resolve_right (ne_of_gt B.K_pos)
  exact ⟨sub_eq_zero.mp hN, by linarith [sub_eq_zero.mp hN, hU]⟩

/-- 精确可区分性判据（中文）：在 `S ≥ 0` 上两速率函数恒等当且仅当
`αN = 1 ∧ αU = 1`。

Exact distinguishability criterion: the two rate functions are identical on
`S ≥ 0` iff `αN = 1 ∧ αU = 1`. -/
theorem agreement_iff (B : MatchedParameterBridge) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔
      (B.αN = 1 ∧ B.αU = 1) := by
  constructor
  · intro h
    exact factors_eq_one_of_two_points B (h B.K (le_of_lt B.K_pos))
      (h (2 * B.K) (le_of_lt (two_K_pos B)))
  · intro h S _
    obtain ⟨hN, hU⟩ := h
    show NCOMP.noncompetitiveRate B.V B.K S B.αN =
      UNCOMP.uncompetitiveRate B.V B.K S B.αU
    rw [hN, hU]
    exact (uninhibited_coincidence B.V B.K S).1

/-- 两点判据（中文）：`S = K` 与 `S = 2K` 两处同时相等当且仅当
`αN = 1 ∧ αU = 1`。

Two-point criterion: equality at `S = K` and `S = 2K` iff
`αN = 1 ∧ αU = 1`. -/
theorem two_point_iff (B : MatchedParameterBridge) :
    (B.leftRate B.K = B.rightRate B.K ∧
      B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) ↔
        (B.αN = 1 ∧ B.αU = 1) :=
  ⟨fun h => factors_eq_one_of_two_points B h.1 h.2,
   fun h => ⟨(agreement_iff B).mpr h B.K (le_of_lt B.K_pos),
     (agreement_iff B).mpr h (2 * B.K) (le_of_lt (two_K_pos B))⟩⟩

/-- 可区分性（中文）：只要两个抑制因子不同时为 `1`，就存在 `S ≥ 0` 把两侧
速率分开。

Distinguishability: unless both inhibition factors equal one, some `S ≥ 0`
separates the two rates. -/
theorem distinguishability (B : MatchedParameterBridge)
    (h : ¬ (B.αN = 1 ∧ B.αU = 1)) :
    ∃ S : ℝ, 0 ≤ S ∧ B.leftRate S ≠ B.rightRate S := by
  by_contra hcon
  have hcon' : ∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S := by
    intro S hS
    by_contra hne
    exact hcon ⟨S, hS, hne⟩
  exact h ((agreement_iff B).mp hcon')

/-! ## Order: general criterion, matched-factor separation -/

/-- 一般序判据（中文）：在 `S > 0` 处 `leftRate S < rightRate S` 当且仅当
`(αU − αN)·S < (αN − 1)·K`。

General order criterion: `leftRate S < rightRate S ↔
(αU − αN)·S < (αN − 1)·K` at `S > 0`. -/
theorem point_order_iff (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S ↔ (B.αU - B.αN) * S < (B.αN - 1) * B.K := by
  rw [left_lt_right_iff B hS]
  constructor <;> intro h <;> nlinarith [h]

/-- 匹配因子下的严格分离（中文）：`αN = αU = α > 1` 时，对每个 `S > 0`
都有 `leftRate S < rightRate S`；两条曲线在 `S = 0` 处同为零、在 `S → ∞` 时
同趋于 `V/α`，但在每个有限正底物浓度处严格分开。

Strict separation at a matched factor: for `αN = αU = α > 1`, at every
`S > 0` we have `leftRate S < rightRate S`; the two curves agree at `S = 0`
and share the asymptote `V/α` at `S → ∞`, but are strictly separated at every
finite positive substrate concentration. -/
theorem matched_lt (B : MatchedParameterBridge) (hmatch : B.αN = B.αU)
    (hα : 1 < B.αN) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S := by
  rw [point_order_iff B hS, hmatch]
  nlinarith [B.K_pos]

/-- 匹配因子下的中值位置（中文）：`αN = αU = α > 1`、`S > 0` 时
`leftRate S = uninhibitedRate S / α` 且 `leftRate S < rightRate S <
uninhibitedRate S`。非竞争性抑制是未抑制速率的均匀 `1/α` 缩放；反竞争性
抑制在每个有限正底物浓度处都严格位于它与未抑制速率之间。

Middle position at a matched factor: for `αN = αU = α > 1` and `S > 0`,
`leftRate S = uninhibitedRate S / α` and `leftRate S < rightRate S <
uninhibitedRate S`.  Noncompetitive inhibition is the uniform `1/α` scaling of
the uninhibited rate; uncompetitive inhibition lies strictly between it and the
uninhibited rate at every finite positive substrate concentration. -/
theorem matched_middle (B : MatchedParameterBridge) (hmatch : B.αN = B.αU)
    (hα : 1 < B.αN) {S : ℝ} (hS : 0 < S) :
    B.leftRate S < B.rightRate S ∧ B.rightRate S < B.uninhibitedRate S := by
  constructor
  · exact matched_lt B hmatch hα hS
  · have hU : 1 < B.αU := hmatch ▸ hα
    have h := UNCOMP.inhibited_rate_lt_uninhibited_mm B.V_pos B.K_pos hS hU
    simpa [MatchedParameterBridge.rightRate, MatchedParameterBridge.uninhibitedRate,
      NCOMP.mmRate, UNCOMP.mmRate] using h

/-- 匹配因子下左侧速率是未抑制速率的 `1/α` 倍（中文）：对一切 `S`，
`leftRate S = uninhibitedRate S / αN`。

At a matched factor the left rate is the uninhibited rate scaled by `1/α`:
`leftRate S = uninhibitedRate S / αN` for every `S`. -/
theorem leftRate_eq_uninhibited_div (B : MatchedParameterBridge) (S : ℝ) :
    B.leftRate S = B.uninhibitedRate S / B.αN := by
  unfold MatchedParameterBridge.leftRate MatchedParameterBridge.uninhibitedRate
    NCOMP.noncompetitiveRate NCOMP.mmRate
  rw [div_mul_eq_mul_div, div_div, div_div]
  rw [mul_comm B.αN (B.K + S)]

/-- 匹配因子下 `S = K` 处的两个值（中文）：`leftRate K = V/(2·α)`，
`rightRate K = V/(1 + α)`；由于 `α > 1`，前者严格更小。

Values at `S = K` at a matched factor: `leftRate K = V/(2·α)` and
`rightRate K = V/(1 + α)`; for `α > 1` the former is strictly smaller. -/
theorem matched_values_at_K (B : MatchedParameterBridge) (hmatch : B.αN = B.αU) :
    B.leftRate B.K = B.V / (2 * B.αN) ∧ B.rightRate B.K = B.V / (1 + B.αN) := by
  constructor
  · unfold MatchedParameterBridge.leftRate NCOMP.noncompetitiveRate
    field_simp [ne_of_gt B.αN_pos, ne_of_gt B.K_pos]
    ring
  · unfold MatchedParameterBridge.rightRate UNCOMP.uncompetitiveRate
    rw [hmatch]
    field_simp [ne_of_gt B.αN_pos, ne_of_gt B.K_pos]

/-- 匹配因子下的公共渐近值（中文）：`αN = αU` 时两条速率曲线都以 `V/αN`
为底物无穷远的极限；它们在 `S = 0` 处同为零，在 `S → ∞` 时同趋于 `V/αN`，
但在每个有限正 `S` 处严格分开（`matched_lt`）。

Common asymptote at a matched factor: for `αN = αU` both rate curves tend to
`V/αN` as `S → ∞`; they agree at `S = 0` and share this asymptote, but are
strictly separated at every finite positive `S` (`matched_lt`). -/
theorem matched_asymptote (B : MatchedParameterBridge) (hmatch : B.αN = B.αU) :
    Filter.Tendsto B.leftRate Filter.atTop (nhds (B.V / B.αN)) ∧
      Filter.Tendsto B.rightRate Filter.atTop (nhds (B.V / B.αN)) := by
  constructor
  · have h := NCOMP.noncompetitive_asymptote (V := B.V) (K := B.K) (α := B.αN)
      B.K_pos B.αN_pos
    show Filter.Tendsto (fun S => NCOMP.noncompetitiveRate B.V B.K S B.αN)
      Filter.atTop (nhds (B.V / B.αN))
    simpa [NCOMP.apparentVmax] using h
  · have h := UNCOMP.uncompetitive_asymptote (V := B.V) (K := B.K) (α := B.αN)
      B.V_pos B.K_pos B.αN_pos
    have h2 : B.rightRate = fun S => UNCOMP.uncompetitiveRate B.V B.K S B.αN := by
      funext S
      unfold MatchedParameterBridge.rightRate
      rw [hmatch]
    rw [h2]
    simpa [UNCOMP.apparentVmax] using h

/-! ## The unique crossing point -/

/-- 唯一交点（中文）：若 `αU ≠ αN`，则在 `S > 0` 处两速率相等当且仅当
`S = K·(αN − 1)/(αU − αN)`。

Unique crossing point: if `αU ≠ αN`, then at `S > 0` the two rates agree iff
`S = K·(αN − 1)/(αU − αN)`. -/
theorem crossing_point_iff (B : MatchedParameterBridge) (hR : B.αU ≠ B.αN)
    {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ S = B.K * (B.αN - 1) / (B.αU - B.αN) := by
  have hR' : B.αU - B.αN ≠ 0 := sub_ne_zero.mpr hR
  rw [point_agreement_iff B hS]
  constructor
  · intro h
    have key : B.K * (B.αN - 1) / (B.αU - B.αN) = S :=
      (div_eq_iff hR').mpr (by linear_combination h)
    exact key.symm
  · intro h
    have key : B.K * (B.αN - 1) / (B.αU - B.αN) = S := h.symm
    have := (div_eq_iff hR').mp key
    linear_combination this

/-- 交点为正的判据（中文）：若 `αU ≠ αN`，则交点
`S* = K·(αN − 1)/(αU − αN) > 0` 当且仅当 `(αN − 1)·(αU − αN) > 0`。

Positivity of the crossing point: if `αU ≠ αN`, then
`S* > 0` iff `(αN − 1)·(αU − αN) > 0`. -/
theorem crossing_point_pos_iff (B : MatchedParameterBridge) (hR : B.αU ≠ B.αN) :
    0 < B.K * (B.αN - 1) / (B.αU - B.αN) ↔
      0 < (B.αN - 1) * (B.αU - B.αN) :=
  mul_div_pos_iff B.K_pos (sub_ne_zero.mpr hR)

/-- 同侧判据（中文）：`(αN − 1)·(αU − αN) > 0` 当且仅当
`αU` 与 `αN` 位于 `1` 的同一侧且严格远离，即 `1 < αN < αU` 或
`αU < αN < 1`。

Same-side criterion: `(αN − 1)·(αU − αN) > 0` iff `αU` lies on the same side
of `αN` as `αN` lies of `1`, i.e. `1 < αN < αU` or `αU < αN < 1`. -/
theorem crossing_point_pos_iff' (B : MatchedParameterBridge) :
    0 < (B.αN - 1) * (B.αU - B.αN) ↔
      (1 < B.αN ∧ B.αN < B.αU) ∨ (B.αU < B.αN ∧ B.αN < 1) := by
  rw [mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-! ## Shared mixed-inhibition parent and family coincidence -/

/-- 两侧混合抑制母律是同一公式（中文）：`NCOMP.mixedRate` 与
`UNCOMP.mixedRate` 逐点相等。

The two mixed-inhibition parent laws are the same formula. -/
theorem mixedRate_agreement (V K S α β : ℝ) :
    NCOMP.mixedRate V K S α β = UNCOMP.mixedRate V K S α β := rfl

/-- 两侧 Michaelis–Menten 速率是同一公式（中文）。

The two Michaelis–Menten rate forms are the same formula. -/
theorem mmRate_agreement (V K S : ℝ) : NCOMP.mmRate V K S = UNCOMP.mmRate V K S := rfl

/-- 左端是母律的对角线切片（中文）：`noncompetitiveRate V K S α =
mixedRate V K S α α`。

The left law is the diagonal slice of the parent law:
`noncompetitiveRate V K S α = mixedRate V K S α α`. -/
theorem ncomp_slice {V K S α : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) :
    NCOMP.noncompetitiveRate V K S α = NCOMP.mixedRate V K S α α :=
  (NCOMP.noncompetitive_rate_of_mixed_diagonal hV hK hS hα).symm

/-- 右端是母律的 `α = 1` 切片（中文）。
The right law is the `α = 1` slice of the parent law. -/
theorem uncomp_slice (V K S α : ℝ) :
    UNCOMP.uncompetitiveRate V K S α = UNCOMP.mixedRate V K S 1 α :=
  UNCOMP.uncompetitiveRate_eq_mixedRate V K S α

/-- 两条切片仅在未抑制点相交（中文）：对角线切片与 `α = 1` 切片在 `S ≥ 0`
上恒等当且仅当两个因子都为 `1`。

The two slices meet only at the uninhibited point: the diagonal slice and the
`α = 1` slice are identical on `S ≥ 0` iff both factors equal `1`. -/
theorem slices_agree_iff_uninhibited {V K αN αU : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hN : 0 < αN) (hU : 0 < αU) :
    (∀ S : ℝ, 0 ≤ S →
      NCOMP.mixedRate V K S αN αN = UNCOMP.mixedRate V K S 1 αU) ↔
        (αN = 1 ∧ αU = 1) := by
  constructor
  · intro h
    refine (agreement_iff ⟨V, K, αN, αU, hV, hK, hN, hU⟩).mp ?_
    intro S hS
    rcases lt_or_eq_of_le hS with hSpos | rfl
    · exact (ncomp_slice hV hK hSpos hN).trans
        ((h S (le_of_lt hSpos)).trans (uncomp_slice V K S αU).symm)
    · unfold MatchedParameterBridge.leftRate MatchedParameterBridge.rightRate
        NCOMP.noncompetitiveRate UNCOMP.uncompetitiveRate
      norm_num
  · intro h S hS
    obtain ⟨hN, hU⟩ := h
    rw [hN, hU]
    rfl

/-- 族层面重写（中文）：非竞争速率等于 `α = 1` 的反竞争速率，取
`V ↦ V/αN`；这是参数空间重写，不是同参数等价。

Family-level rewrite: the noncompetitive rate equals the uncompetitive rate
with `α = 1` under `V ↦ V/αN`; this is a parameter-space rewrite, not a
same-parameter equivalence. -/
theorem ncomp_eq_uncomp_one (V K S α : ℝ) :
    NCOMP.noncompetitiveRate V K S α = UNCOMP.uncompetitiveRate (V / α) K S 1 := by
  unfold NCOMP.noncompetitiveRate UNCOMP.uncompetitiveRate
  norm_num

/-- 族层面重写（中文）：反竞争速率等于 `α = 1` 的非竞争速率，取
`V ↦ V/α`、`K ↦ K/α`。

Family-level rewrite: the uncompetitive rate equals the noncompetitive rate
with `α = 1` under `V ↦ V/α`, `K ↦ K/α`. -/
theorem uncomp_eq_ncomp_one (V K S α : ℝ) (hα : α ≠ 0) :
    UNCOMP.uncompetitiveRate V K S α = NCOMP.noncompetitiveRate (V / α) (K / α) S 1 := by
  unfold UNCOMP.uncompetitiveRate NCOMP.noncompetitiveRate
  field_simp [hα]

/-- 左族经参数重写等于两参数 Michaelis–Menten 族（中文）。
The left family, after a parameter rewrite, is the two-parameter
Michaelis–Menten family. -/
theorem ncomp_family_eq_mm : ncompRateLawFamily = mmRateLawFamily := by
  ext f
  constructor
  · rintro ⟨V, K, α, hV, hK, hα, rfl⟩
    refine ⟨V / α, K, div_pos hV hα, hK, ?_⟩
    funext S
    rfl
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨A, B, 1, hA, hB, one_pos, ?_⟩
    funext S
    unfold NCOMP.noncompetitiveRate NCOMP.mmRate
    norm_num

/-- 右族经参数重写等于两参数 Michaelis–Menten 族（中文）。
The right family, after a parameter rewrite, is the two-parameter
Michaelis–Menten family. -/
theorem uncomp_family_eq_mm : uncompRateLawFamily = mmRateLawFamily := by
  ext f
  constructor
  · rintro ⟨V, K, α, hV, hK, hα, rfl⟩
    refine ⟨V / α, K / α, div_pos hV hα, div_pos hK hα, ?_⟩
    funext S
    rw [UNCOMP.uncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)]
    rw [UNCOMP.apparentVmax_eq, UNCOMP.apparentKm_eq]
    rfl
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨A, B, 1, hA, hB, one_pos, ?_⟩
    funext S
    rw [UNCOMP.uncompetitiveRate_one_eq_mmRate]
    rfl

/-- 族层面观察等价（中文）：两侧速率律族的函数集合完全相同；但这只是
「自由重参数化后」的函数族重合，不构成同参数等价——匹配参数下两侧速率
在 `αN = αU = 1` 之外严格可区分（`agreement_iff`）。

Family-level observational coincidence: the two rate-law families are exactly
the same set of functions; this is only a coincidence after free
reparametrization, not a same-parameter equivalence — under the matched bridge
the rates are strictly distinguishable away from `αN = αU = 1`
(`agreement_iff`). -/
theorem rateLawFamily_eq : ncompRateLawFamily = uncompRateLawFamily :=
  ncomp_family_eq_mm.trans uncomp_family_eq_mm.symm

/-! ## Apparent-parameter geometry -/

/-- 左侧表观参数对（中文）：`(V/αN, K)`。
Left apparent pair `(V/αN, K)`. -/
theorem left_apparent_pair (B : MatchedParameterBridge) :
    B.leftApparentVmax = B.V / B.αN ∧ B.leftApparentKm = B.K :=
  ⟨NCOMP.apparentVmax_diag B.V B.αN,
    NCOMP.apparentKm_diag B.K B.αN (ne_of_gt B.αN_pos)⟩

/-- 右侧表观参数对（中文）：`(V/αU, K/αU)`。
Right apparent pair `(V/αU, K/αU)`. -/
theorem right_apparent_pair (B : MatchedParameterBridge) :
    B.rightApparentVmax = B.V / B.αU ∧ B.rightApparentKm = B.K / B.αU :=
  ⟨UNCOMP.apparentVmax_eq B.V B.αU, UNCOMP.apparentKm_eq B.K B.αU⟩

/-- 左侧表观参数比（中文）：`leftApparentVmax / leftApparentKm = V/(αN·K)`；
非竞争性抑制保持 `K_m = K`，只把表观最大速率除以 `αN`。

Left apparent ratio: `leftApparentVmax / leftApparentKm = V/(αN·K)`;
noncompetitive inhibition keeps `K_m = K` and divides only the apparent maximum
velocity by `αN`. -/
theorem left_apparent_ratio (B : MatchedParameterBridge) :
    B.leftApparentVmax / B.leftApparentKm = B.V / (B.αN * B.K) := by
  obtain ⟨h1, h2⟩ := left_apparent_pair B
  rw [h1, h2]
  field_simp [ne_of_gt B.αN_pos, ne_of_gt B.K_pos]

/-- 右侧表观参数比不变（中文）：`rightApparentVmax / rightApparentKm = V/K`，
与 `αU` 无关；这正是右卡片「表观参数按同一因子降低」的不变量表述。

The right apparent ratio is invariant:
`rightApparentVmax / rightApparentKm = V/K`, independent of `αU`; this is the
invariant form of the right card's "both apparent parameters are reduced by the
same factor". -/
theorem right_apparent_ratio (B : MatchedParameterBridge) :
    B.rightApparentVmax / B.rightApparentKm = B.V / B.K := by
  obtain ⟨h1, h2⟩ := right_apparent_pair B
  rw [h1, h2]
  field_simp [ne_of_gt B.αU_pos, ne_of_gt B.K_pos]

/-- 匹配因子下的表观参数签名（中文）：`αN = αU = α` 时两侧表观最大速率相同
（都等于 `V/α`），而左侧表观 Michaelis 常数是右侧的 `α` 倍（`K` 对 `K/α`）；
非竞争性抑制只降低表观 `V_max`，反竞争性抑制同时降低表观 `V_max` 与表观
`K_m`。

Apparent-parameter signature at a matched factor: for `αN = αU = α` the two
apparent maximum velocities agree (both `V/α`), while the left apparent
Michaelis constant is `α` times the right one (`K` versus `K/α`).
Noncompetitive inhibition lowers only the apparent `V_max`, uncompetitive
inhibition lowers both the apparent `V_max` and the apparent `K_m`. -/
theorem matched_apparent_scale (B : MatchedParameterBridge) (hmatch : B.αN = B.αU) :
    B.leftApparentVmax = B.rightApparentVmax ∧
      B.leftApparentKm = B.αU * B.rightApparentKm := by
  obtain ⟨h1, h2⟩ := left_apparent_pair B
  obtain ⟨h3, h4⟩ := right_apparent_pair B
  constructor
  · rw [h1, h3, hmatch]
  · rw [h2, h4]
    field_simp [ne_of_gt B.αU_pos]

/-- 表观参数对相重的判据（中文）：同一组 `(V,K)` 下两侧表观参数对相等当且
仅当 `α = 1`。两侧表观 `V_max` 分量恒等，因此判据完全由表观 `K_m` 的
`K` 对 `K/α` 决定。

Apparent-pair criterion: at the same `(V,K)` the two apparent pairs agree iff
`α = 1`.  The apparent `V_max` components are always equal, so the criterion is
carried entirely by the apparent `K_m` pair `K` versus `K/α`. -/
theorem apparent_pairs_iff {V K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    (NCOMP.apparentVmax V α = UNCOMP.apparentVmax V α ∧
      NCOMP.apparentKm K α α = UNCOMP.apparentKm K 1 α) ↔ α = 1 := by
  constructor
  · rintro ⟨-, h2⟩
    have h2' : K = K / α := by
      simpa [NCOMP.apparentKm_diag K α (ne_of_gt hα), UNCOMP.apparentKm_eq K α] using h2
    have hmul : K * α = K := by
      rw [eq_div_iff (ne_of_gt hα)] at h2'
      exact h2'
    have hKne : K ≠ 0 := ne_of_gt hK
    exact mul_left_cancel₀ hKne (by simpa using hmul)
  · rintro rfl
    constructor
    · rfl
    · rw [NCOMP.apparentKm_diag K 1 one_ne_zero, UNCOMP.apparentKm_eq K 1]
      norm_num

/-! ## Mechanism-level transfer and law realisation -/

/-- 规范实现机制的底物常数（中文）：`(realizedMechanism Vm Km).Ks = Km`。
Substrate constant of the canonical mechanism:
`(realizedMechanism Vm Km).Ks = Km`. -/
theorem realizedMechanism_Ks (Vm Km : ℝ) (hVm : 0 < Vm) (hKm : 0 < Km) :
    (realizedMechanism Vm Km hVm hKm).Ks = Km := by
  unfold UNCOMP.RapidEquilibrium.Ks realizedMechanism
  simp [ChemLean.Kernel.PreEquilibriumApprox.K_eq]

/-- 规范实现机制的抑制因子（中文）：`I = 0` 时 `alpha = 1`。
Inhibition factor of the canonical mechanism: with `I = 0`, `alpha = 1`. -/
theorem realizedMechanism_alpha (Vm Km : ℝ) (hVm : 0 < Vm) (hKm : 0 < Km) :
    (realizedMechanism Vm Km hVm hKm).alpha = 1 := by
  unfold UNCOMP.RapidEquilibrium.alpha UNCOMP.RapidEquilibrium.Ki realizedMechanism
  simp [ChemLean.Kernel.PreEquilibriumApprox.K_eq]

/-- 规范实现机制的速率（中文）：对 `S ≥ 0`，
`(realizedMechanism Vm Km).rate S = uncompetitiveRate Vm Km S 1`。
Rate of the canonical mechanism: for `S ≥ 0`,
`(realizedMechanism Vm Km).rate S = uncompetitiveRate Vm Km S 1`. -/
theorem realizedMechanism_rate (Vm Km : ℝ) (hVm : 0 < Vm) (hKm : 0 < Km)
    {S : ℝ} (hS : 0 ≤ S) :
    (realizedMechanism Vm Km hVm hKm).rate S = UNCOMP.uncompetitiveRate Vm Km S 1 := by
  rw [(realizedMechanism Vm Km hVm hKm).rate_eq_uncompetitiveRate S hS,
    realizedMechanism_Ks, realizedMechanism_alpha]
  rfl

/-- 右侧快速平衡机制到左侧非竞争律的转移（中文）：对任意正 `αN`，每个反竞争
快速平衡机制 `M` 的速率都可被一个非竞争速率律在 `S ≥ 0` 上精确复现，取
`V = αN·(M.Vmax/M.alpha)`、`K = M.Ks/M.alpha`。这是观察接口上的复现，不是
同一个微观机制的识别。

Transfer from a right rapid-equilibrium mechanism to a left noncompetitive law:
for every positive `αN`, the rate of every uncompetitive rapid-equilibrium
mechanism `M` is exactly reproduced on `S ≥ 0` by a noncompetitive rate law
with `V = αN·(M.Vmax/M.alpha)` and `K = M.Ks/M.alpha`.  This is a
reproduction at the observation interface, not an identification of the two
microscopic mechanisms. -/
theorem mechanism_transfer (M : UNCOMP.RapidEquilibrium) (αN : ℝ) (hαN : 0 < αN) :
    ∃ V K : ℝ, 0 < V ∧ 0 < K ∧ ∀ S : ℝ, 0 ≤ S →
      NCOMP.noncompetitiveRate V K S αN = M.rate S := by
  have hV : 0 < αN * (M.Vmax / M.alpha) :=
    mul_pos hαN (div_pos M.Vmax_pos M.alpha_pos)
  have hK : 0 < M.Ks / M.alpha := div_pos M.Ks_pos M.alpha_pos
  refine ⟨αN * (M.Vmax / M.alpha), M.Ks / M.alpha, hV, hK, ?_⟩
  intro S hS
  have hM : M.rate S = UNCOMP.uncompetitiveRate M.Vmax M.Ks S M.alpha :=
    M.rate_eq_uncompetitiveRate S hS
  rw [hM]
  have hd1 : 0 < M.Ks / M.alpha + S :=
    add_pos_of_pos_of_nonneg hK hS
  have hd2 : 0 < M.Ks + M.alpha * S :=
    add_pos_of_pos_of_nonneg M.Ks_pos (mul_nonneg (le_of_lt M.alpha_pos) hS)
  unfold NCOMP.noncompetitiveRate UNCOMP.uncompetitiveRate
  field_simp [ne_of_gt M.alpha_pos, ne_of_gt hαN, ne_of_gt hd1, ne_of_gt hd2]

/-- 机制实现（中文）：每个非竞争速率律 `(V,K,αN)` 都可被某个反竞争快速平衡
机制在其观察接口上复现：取该机制 `Vmax = V/αN`、`Ks = K`、`I = 0`（故
`alpha = 1`）。

Mechanism realisation: every noncompetitive rate law `(V,K,αN)` is reproduced
at its observation interface by some uncompetitive rapid-equilibrium mechanism:
take `Vmax = V/αN`, `Ks = K`, `I = 0` (hence `alpha = 1`). -/
theorem law_realization {V K α : ℝ} (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    ∃ M : UNCOMP.RapidEquilibrium, ∀ S : ℝ, 0 ≤ S →
      M.rate S = NCOMP.noncompetitiveRate V K S α := by
  have hV' : 0 < V / α := div_pos hV hα
  refine ⟨realizedMechanism (V / α) K hV' hK, ?_⟩
  intro S hS
  rw [realizedMechanism_rate (V / α) K hV' hK hS]
  unfold UNCOMP.uncompetitiveRate NCOMP.noncompetitiveRate
  norm_num

/-! ## Card-level anchors -/

/-- 左端卡片主定理在桥上的实例（中文）：`card_primary_left` 说明左端速率正好
是混合抑制母律的对角线切片，即 `NCOMP.noncompetitive_rate_of_mixed_diagonal`
在桥参数处的实例。

The left card's primary statement on the bridge: the left rate is exactly the
diagonal slice of the mixed-inhibition parent, i.e.
`NCOMP.noncompetitive_rate_of_mixed_diagonal` instantiated at the bridge
parameters. -/
theorem card_primary_left (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    NCOMP.mixedRate B.V B.K S B.αN B.αN = B.leftRate S :=
  NCOMP.noncompetitive_rate_of_mixed_diagonal B.V_pos B.K_pos hS B.αN_pos

/-- 右端卡片主定理在桥上的实例（中文）：`rightRate` 满足
`UNCOMP.uncompetitive_inhibition_law` 的速率律、表观参数与上界条款。

The right card's primary statement on the bridge: `rightRate` satisfies the
rate-law, apparent-parameter and upper-bound clauses of
`UNCOMP.uncompetitive_inhibition_law`. -/
theorem card_primary_right (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) :
    B.rightRate S = UNCOMP.mixedRate B.V B.K S 1 B.αU ∧
      B.rightApparentVmax = B.V / B.αU ∧
      B.rightApparentKm = B.K / B.αU ∧
      B.rightRate S < B.rightApparentVmax := by
  obtain ⟨h1, -, -, h4, h5, h6, -⟩ :=
    UNCOMP.uncompetitive_inhibition_law B.V_pos B.K_pos hS B.αU_pos
  exact ⟨h1, h4, h5, h6⟩

end ChemRelation
