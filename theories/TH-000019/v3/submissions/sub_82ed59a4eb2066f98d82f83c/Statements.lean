/-
  ChemRelation — statements of the relation between TH-000019 Noncompetitive
  Inhibition (namespace `NCOMP`) and TH-000022 Uncompetitive Inhibition
  (namespace `UNCOMP`).

  Main result / 主结果
  -------------------
  `ResultStatement` bundles the comparison clauses.

  1. Shared parent / 共享母律: both card laws are slices of the same
     mixed-inhibition parent `V·S/(α·K + β·S)` — the noncompetitive law is the
     diagonal slice `β = αN`, the uncompetitive law is the `α = 1` slice — and
     the two slices are identical on `S ≥ 0` only at the uninhibited point.

  2. Distinguishability / 可区分性: on a matched-parameter bridge, the two rate
     functions are identical on `S ≥ 0` **iff** `αN = 1 ∧ αU = 1`.  A single
     reading at `S > 0` agrees iff `(αN − 1)·K = (αU − αN)·S`; when
     `αU ≠ αN` the agreement set in `S > 0` is the single point
     `K·(αN − 1)/(αU − αN)`.  Two exact readings at `S = K` and `S = 2K`
     already separate every parameter pair except the uninhibited one, while
     equality at `S = K` alone only says `αU = 2αN − 1`.

  3. Matched factor / 匹配因子: at `αN = αU = α > 1` the noncompetitive rate is
     the uniform `1/α` scaling of the uninhibited rate, the uncompetitive rate
     lies strictly between them at every `S > 0`, and the two curves share the
     value `0` at `S = 0` and the asymptote `V/α` as `S → ∞`.

  4. Apparent parameters / 表观参数: the left apparent pair is `(V/αN, K)` and
     the right one is `(V/αU, K/αU)`.  At a matched factor the apparent maximum
     velocities coincide and the left apparent Michaelis constant is `α` times
     the right one; the two pairs agree iff `α = 1`.

  5. Family coincidence / 族重合: each family is, after a parameter rewrite,
     the two-parameter Michaelis–Menten family; the family sets are equal.
     This is a statement about free reparametrization, not same-parameter
     equivalence.

  6. Mechanism-level transfer / 机制级转移: every right rapid-equilibrium
     mechanism rate is exactly a left noncompetitive law on `S ≥ 0`, and every
     left noncompetitive law is realised by a right rapid-equilibrium
     mechanism with `I = 0`.

  7. Card-level anchors / 卡片级锚点: the two observables satisfy the rate-law,
     apparent-parameter and upper-bound clauses of the two cards' primary
     declarations `NCOMP.noncompetitive_rate_of_mixed_diagonal` and
     `UNCOMP.uncompetitive_inhibition_law`.

  The concrete witnesses in `Examples` are nonempty: `demoBridge`
  (`αN = 2`, `αU = 3`) agrees at the unique crossing point `S = 1` and
  separates at `S = 2`; `demoMatched` (`α = 2`) separates at `S = 1` and shows
  the shared asymptote; a concrete uncompetitive mechanism has rate `36/13`
  at `S = 6` and is reproduced by the noncompetitive law
  `(V,K,αN) = (6, 1/2, 2)`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs

set_option linter.unusedVariables false

namespace ChemRelation

/-- 主结果陈述（中文）：两条卡片级速率律是同一混合抑制母律的不同切片；在
匹配的未抑制 `V`、`K` 与物理定义域 `S ≥ 0` 上，两侧速率函数恒等当且仅当两个
抑制因子都为 `1`；单个 `S > 0` 读数相等当且仅当
`(αN − 1)·K = (αU − αN)·S`；`S = K` 与 `S = 2K` 两点测量即可区分除未抑制点外
的所有参数；匹配因子 `α > 1` 时非竞争速率是未抑制速率的 `1/α` 缩放、反竞争
速率严格位于两者之间，且两曲线共享 `S → ∞` 的渐近值 `V/α`；表观参数对分别为
`(V/αN, K)` 与 `(V/αU, K/αU)`；两族速率律经参数重写后重合于 Michaelis–Menten
族，但这不是同参数等价；右端快速平衡机制与左端非竞争律可在观察接口上互相
复现；两侧观测量满足各自卡片主声明的条款。

Primary result statement: the two card-level rate laws are different slices of
one mixed-inhibition parent law.  On matched uninhibited `V`, `K` and the
physical domain `S ≥ 0`, the rate functions are identical iff both inhibition
factors equal `1`; a single reading at `S > 0` agrees iff
`(αN − 1)·K = (αU − αN)·S`; two measurements at `S = K` and `S = 2K`
distinguish every parameter pair except the uninhibited point; at a matched
factor `α > 1` the noncompetitive rate is the uniform `1/α` scaling of the
uninhibited rate, the uncompetitive rate lies strictly between them, and both
curves share the asymptote `V/α` at `S → ∞`; the apparent pairs are
`(V/αN, K)` and `(V/αU, K/αU)`; the two rate-law families coincide with the
Michaelis–Menten family after a parameter rewrite, which is not a
same-parameter equivalence; the right rapid-equilibrium mechanisms and the left
noncompetitive laws reproduce each other at the observation interface; and both
observables satisfy the clauses of their card's primary declaration. -/
structure ResultStatement : Prop where
  /-- **1.** 左端非竞争速率是混合抑制母律的对角线切片。
  The left noncompetitive rate is the diagonal slice of the mixed parent. -/
  shared_parent_left : ∀ {V K S α : ℝ}, 0 < V → 0 < K → 0 < S → 0 < α →
      NCOMP.noncompetitiveRate V K S α = NCOMP.mixedRate V K S α α
  /-- **1.** 右端反竞争速率是混合抑制母律的 `α = 1` 切片。
  The right uncompetitive rate is the `α = 1` slice of the mixed parent. -/
  shared_parent_right : ∀ (V K S α : ℝ),
      UNCOMP.uncompetitiveRate V K S α = UNCOMP.mixedRate V K S 1 α
  /-- **1.** 两侧混合抑制母律是同一公式。
  The two mixed-inhibition parent laws are the same formula. -/
  mixed_parent_agreement : ∀ (V K S α β : ℝ),
      NCOMP.mixedRate V K S α β = UNCOMP.mixedRate V K S α β
  /-- **1.** 两侧 Michaelis–Menten 速率是同一公式。
  The two Michaelis–Menten rate forms are the same formula. -/
  mmRate_agreement : ∀ (V K S : ℝ), NCOMP.mmRate V K S = UNCOMP.mmRate V K S
  /-- **1.** 母律的两条切片仅在未抑制点相交。
  The two slices of the parent meet only at the uninhibited point. -/
  slices_agree_iff_uninhibited : ∀ {V K αN αU : ℝ}, 0 < V → 0 < K → 0 < αN →
      0 < αU →
      ((∀ S : ℝ, 0 ≤ S →
        NCOMP.mixedRate V K S αN αN = UNCOMP.mixedRate V K S 1 αU) ↔
          (αN = 1 ∧ αU = 1))
  /-- **2.** 精确可区分性判据：速率函数在 `S ≥ 0` 上恒等当且仅当两个因子都为 `1`。
  Exact distinguishability criterion: agreement on `S ≥ 0` iff both factors are `1`. -/
  distinguishability_iff : ∀ (B : MatchedParameterBridge),
      (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔
        (B.αN = 1 ∧ B.αU = 1)
  /-- **2.** 单点相等判据。
  Single-point agreement criterion. -/
  point_agreement : ∀ (B : MatchedParameterBridge) {S : ℝ}, 0 < S →
      (B.leftRate S = B.rightRate S ↔ (B.αN - 1) * B.K = (B.αU - B.αN) * S)
  /-- **2.** `S = K` 处相等只给出 `αU = 2αN − 1`。
  Agreement at `S = K` only gives `αU = 2αN − 1`. -/
  half_point_relation : ∀ (B : MatchedParameterBridge),
      (B.leftRate B.K = B.rightRate B.K) ↔ B.αU = 2 * B.αN - 1
  /-- **2.** 唯一交点：`αU ≠ αN` 时相等点唯一。
  Unique crossing point when `αU ≠ αN`. -/
  crossing_point : ∀ (B : MatchedParameterBridge), B.αU ≠ B.αN → ∀ {S : ℝ}, 0 < S →
      (B.leftRate S = B.rightRate S ↔ S = B.K * (B.αN - 1) / (B.αU - B.αN))
  /-- **2.** 交点为正的判据。
  Positivity criterion for the crossing point. -/
  crossing_point_positivity : ∀ (B : MatchedParameterBridge), B.αU ≠ B.αN →
      (0 < B.K * (B.αN - 1) / (B.αU - B.αN) ↔
        0 < (B.αN - 1) * (B.αU - B.αN))
  /-- **2.** 两点判据：`S = K` 与 `S = 2K` 两处相等当且仅当两个因子都为 `1`。
  Two-point criterion: equality at `S = K` and `S = 2K` iff both factors are `1`. -/
  two_point_separation : ∀ (B : MatchedParameterBridge),
      (B.leftRate B.K = B.rightRate B.K ∧
        B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) ↔
          (B.αN = 1 ∧ B.αU = 1)
  /-- **3.** 匹配因子下的严格分离：`α > 1` 时对每个 `S > 0` 左侧严格更低。
  Strict separation at a matched factor `α > 1`. -/
  matched_separation : ∀ (B : MatchedParameterBridge), B.αN = B.αU → 1 < B.αN →
      ∀ {S : ℝ}, 0 < S → B.leftRate S < B.rightRate S
  /-- **3.** 匹配因子下的中值位置：左侧是未抑制速率的 `1/α` 缩放，反竞争速率
  严格位于两者之间。
  Middle position at a matched factor. -/
  matched_middle : ∀ (B : MatchedParameterBridge), B.αN = B.αU → 1 < B.αN →
      ∀ {S : ℝ}, 0 < S →
        B.leftRate S < B.rightRate S ∧ B.rightRate S < B.uninhibitedRate S
  /-- **3.** 匹配因子下左侧速率是未抑制速率的 `1/α` 倍。
  At a matched factor the left rate is the uninhibited rate scaled by `1/α`. -/
  matched_scaling : ∀ (B : MatchedParameterBridge) (S : ℝ),
      B.leftRate S = B.uninhibitedRate S / B.αN
  /-- **3.** 匹配因子下 `S = K` 处的两个值。
  Values at `S = K` at a matched factor. -/
  matched_values_at_K : ∀ (B : MatchedParameterBridge), B.αN = B.αU →
      B.leftRate B.K = B.V / (2 * B.αN) ∧
        B.rightRate B.K = B.V / (1 + B.αN)
  /-- **3.** 匹配因子下的公共渐近值 `V/α`。
  Common asymptote `V/α` at a matched factor. -/
  matched_asymptote : ∀ (B : MatchedParameterBridge), B.αN = B.αU →
      Filter.Tendsto B.leftRate Filter.atTop (nhds (B.V / B.αN)) ∧
        Filter.Tendsto B.rightRate Filter.atTop (nhds (B.V / B.αN))
  /-- **4.** 两侧表观参数对 `(V/αN, K)` 与 `(V/αU, K/αU)`。
  The two apparent pairs `(V/αN, K)` and `(V/αU, K/αU)`. -/
  apparent_pairs : ∀ (B : MatchedParameterBridge),
      B.leftApparentVmax = B.V / B.αN ∧ B.leftApparentKm = B.K ∧
        B.rightApparentVmax = B.V / B.αU ∧ B.rightApparentKm = B.K / B.αU
  /-- **4.** 表观参数比：左端 `V/(αN·K)`，右端 `V/K`（与 `αU` 无关）。
  Apparent ratios: `V/(αN·K)` on the left and `V/K` on the right (independent
  of `αU`). -/
  apparent_ratio : ∀ (B : MatchedParameterBridge),
      B.leftApparentVmax / B.leftApparentKm = B.V / (B.αN * B.K) ∧
        B.rightApparentVmax / B.rightApparentKm = B.V / B.K
  /-- **4.** 匹配因子下表观最大速率相同、左侧表观 `K_m` 是右侧的 `α` 倍。
  At a matched factor the apparent maximum velocities coincide and the left
  apparent `K_m` is `α` times the right one. -/
  matched_apparent_scale : ∀ (B : MatchedParameterBridge), B.αN = B.αU →
      B.leftApparentVmax = B.rightApparentVmax ∧
        B.leftApparentKm = B.αU * B.rightApparentKm
  /-- **4.** 表观参数对相等当且仅当 `α = 1`。
  The apparent pairs agree iff `α = 1`. -/
  apparent_pairs_iff : ∀ {V K α : ℝ}, 0 < K → 0 < α →
      ((NCOMP.apparentVmax V α = UNCOMP.apparentVmax V α ∧
        NCOMP.apparentKm K α α = UNCOMP.apparentKm K 1 α) ↔ α = 1)
  /-- **5.** 族层面重写（非同参数等价）。
  Family-level rewrites (not same-parameter equivalences). -/
  family_rewrite : (∀ (V K S α : ℝ),
        NCOMP.noncompetitiveRate V K S α = UNCOMP.uncompetitiveRate (V / α) K S 1) ∧
      (∀ (V K S α : ℝ), α ≠ 0 →
        UNCOMP.uncompetitiveRate V K S α =
          NCOMP.noncompetitiveRate (V / α) (K / α) S 1)
  /-- **5.** 两侧速率律族的函数集合相同（自由重参数化后的观察重合）。
  The two rate-law families are the same set of functions (observational
  coincidence after free reparametrization). -/
  family_coincidence : ncompRateLawFamily = uncompRateLawFamily
  /-- **6.** 机制实现：每个非竞争律都被某个反竞争快速平衡机制复现。
  Mechanism realisation: every noncompetitive law is reproduced by some
  uncompetitive rapid-equilibrium mechanism. -/
  law_realization : ∀ {V K α : ℝ}, 0 < V → 0 < K → 0 < α →
      ∃ M : UNCOMP.RapidEquilibrium, ∀ S : ℝ, 0 ≤ S →
        M.rate S = NCOMP.noncompetitiveRate V K S α
  /-- **6.** 机制转移：每个反竞争快速平衡机制的速率都被某个非竞争律复现。
  Mechanism transfer: every uncompetitive rapid-equilibrium mechanism rate is
  reproduced by some noncompetitive law. -/
  mechanism_transfer : ∀ (M : UNCOMP.RapidEquilibrium) (α : ℝ), 0 < α →
      ∃ V K : ℝ, 0 < V ∧ 0 < K ∧ ∀ S : ℝ, 0 ≤ S →
        NCOMP.noncompetitiveRate V K S α = M.rate S
  /-- **7.** 左端卡片主声明在桥上的条款。
  Clauses of the left card's primary statement on the bridge. -/
  card_primary_left : ∀ (B : MatchedParameterBridge) {S : ℝ}, 0 < S →
      NCOMP.mixedRate B.V B.K S B.αN B.αN = B.leftRate S
  /-- **7.** 右端卡片主声明在桥上的条款。
  Clauses of the right card's primary statement on the bridge. -/
  card_primary_right : ∀ (B : MatchedParameterBridge) {S : ℝ}, 0 < S →
      B.rightRate S = UNCOMP.mixedRate B.V B.K S 1 B.αU ∧
        B.rightApparentVmax = B.V / B.αU ∧
        B.rightApparentKm = B.K / B.αU ∧
        B.rightRate S < B.rightApparentVmax

/-- 主结果（中文）：`ResultStatement` 成立。关系类型为可区分性（以匹配参数桥
为前提），不是等价：两族速率律只在未抑制点 `αN = αU = 1` 处同参数重合；
其余参数下稳态速率测量可以区分两种理论，匹配因子 `α > 1` 时两条曲线在
`S = 0` 与 `S → ∞` 处重合、在每个有限正底物浓度处严格分开。

Primary result: `ResultStatement` holds.  The relation is distinguishability
(conditional on the matched-parameter bridge), not equivalence: at the same
parameters the two rate-law families coincide only at the uninhibited point
`αN = αU = 1`; at every other parameter steady-state rate measurements
distinguish the theories, and at a matched factor `α > 1` the two curves
coincide at `S = 0` and as `S → ∞` but are strictly separated at every finite
positive substrate concentration. -/
theorem Result : ResultStatement where
  shared_parent_left := fun hV hK hS hα => ncomp_slice hV hK hS hα
  shared_parent_right := fun V K S α => uncomp_slice V K S α
  mixed_parent_agreement := fun V K S α β => mixedRate_agreement V K S α β
  mmRate_agreement := fun V K S => mmRate_agreement V K S
  slices_agree_iff_uninhibited :=
    fun hV hK hN hU => slices_agree_iff_uninhibited hV hK hN hU
  distinguishability_iff := fun B => agreement_iff B
  point_agreement := fun B {S} hS => point_agreement_iff B hS
  half_point_relation := fun B => half_point_eq_iff B
  crossing_point := fun B hR S hS => crossing_point_iff B hR hS
  crossing_point_positivity := fun B hR => crossing_point_pos_iff B hR
  two_point_separation := fun B => two_point_iff B
  matched_separation := fun B hmatch hα S hS => matched_lt B hmatch hα hS
  matched_middle := fun B hmatch hα S hS => matched_middle B hmatch hα hS
  matched_scaling := fun B S => leftRate_eq_uninhibited_div B S
  matched_values_at_K := fun B hmatch => matched_values_at_K B hmatch
  matched_asymptote := fun B hmatch => matched_asymptote B hmatch
  apparent_pairs := fun B =>
    ⟨(left_apparent_pair B).1, (left_apparent_pair B).2,
      (right_apparent_pair B).1, (right_apparent_pair B).2⟩
  apparent_ratio := fun B => ⟨left_apparent_ratio B, right_apparent_ratio B⟩
  matched_apparent_scale := fun B hmatch => matched_apparent_scale B hmatch
  apparent_pairs_iff := fun hK hα => apparent_pairs_iff hK hα
  family_rewrite := ⟨ncomp_eq_uncomp_one, uncomp_eq_ncomp_one⟩
  family_coincidence := rateLawFamily_eq
  law_realization := fun hV hK hα => law_realization hV hK hα
  mechanism_transfer := fun M α hα => mechanism_transfer M α hα
  card_primary_left := fun B {S} hS => card_primary_left B hS
  card_primary_right := fun B {S} hS => card_primary_right B hS

/-! ## Named corollaries -/

/-- 未抑制共同速率（中文）：`α = 1` 时两条卡片级速率律都等于 `V·S/(K+S)`。
Common uninhibited rate: at `α = 1` both card-level rate laws equal
`V·S/(K+S)`. -/
theorem uninhibited_common_rate (V K S : ℝ) :
    NCOMP.noncompetitiveRate V K S 1 = NCOMP.mmRate V K S ∧
      UNCOMP.uncompetitiveRate V K S 1 = NCOMP.mmRate V K S :=
  ⟨(uninhibited_coincidence V K S).2,
    (uninhibited_coincidence V K S).1.symm.trans (uninhibited_coincidence V K S).2⟩

/-- 可区分性（中文）：只要两个抑制因子不同时为 `1`，就存在 `S ≥ 0` 把两侧
速率分开。
Distinguishability: unless both inhibition factors equal one, some `S ≥ 0`
separates the two rates. -/
theorem distinguishability_statement (B : MatchedParameterBridge)
    (h : ¬ (B.αN = 1 ∧ B.αU = 1)) :
    ∃ S : ℝ, 0 ≤ S ∧ B.leftRate S ≠ B.rightRate S :=
  distinguishability B h

/-- 匹配因子判据（中文）：若两侧抑制因子相等，则速率函数恒等当且仅当该
公共因子为 `1`。
Matched-factor criterion: if the two inhibition factors are equal, the rate
functions are identical iff the common factor is `1`. -/
theorem matched_rate_equivalence (B : MatchedParameterBridge) (hmatch : B.αN = B.αU) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔ B.αN = 1 := by
  rw [agreement_iff B, and_iff_left_iff_imp]
  intro h1
  exact hmatch.symm.trans h1

/-- 相容性边界（中文）：`αN = αU = 1` 时两侧速率在整个 `S ≥ 0` 上重合。
Compatibility boundary: at `αN = αU = 1` the two rates coincide on all of
`S ≥ 0`. -/
theorem boundary (B : MatchedParameterBridge) (hmatch : B.αN = B.αU)
    (h1 : B.αN = 1) : ∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S :=
  (matched_rate_equivalence B hmatch).mpr h1

/-- 排除点引理（中文）：匹配因子 `α > 1` 时，`S = K` 是一个具体的分离点：
左侧为 `V/(2α)`、右侧为 `V/(1+α)`，前者严格更小；在 `S = 2K` 处同样分离。
Exclusion points: at a matched factor `α > 1`, `S = K` is a concrete
separating point — the left value `V/(2α)` is strictly below the right value
`V/(1+α)`; the curves are also separated at `S = 2K`. -/
theorem exclusion_point (B : MatchedParameterBridge) (hmatch : B.αN = B.αU)
    (hα : 1 < B.αN) :
    0 ≤ B.K ∧ B.leftRate B.K < B.rightRate B.K ∧
      0 ≤ 2 * B.K ∧ B.leftRate (2 * B.K) < B.rightRate (2 * B.K) := by
  have hK2 : 0 < 2 * B.K := two_K_pos B
  refine ⟨le_of_lt B.K_pos, matched_lt B hmatch hα B.K_pos,
    le_of_lt hK2, matched_lt B hmatch hα hK2⟩

/-- 匹配因子下的交叉值（中文）：`αN = αU = α` 时在 `S = K` 处左侧为
`V/(2α)`、右侧为 `V/(1+α)`，两者仅在 `α = 1` 时相等。
Crossing values at a matched factor: at `S = K` the left value is `V/(2α)`
and the right value is `V/(1+α)`; they agree only at `α = 1`. -/
theorem crossing_value (B : MatchedParameterBridge) (hmatch : B.αN = B.αU) :
    B.leftRate B.K = B.V / (2 * B.αN) ∧
      B.rightRate B.K = B.V / (1 + B.αN) :=
  matched_values_at_K B hmatch

/-! ## Concrete witnesses -/

namespace Examples

/-- 具体桥（独立因子，中文）：`V = 1`、`K = 1`、`αN = 2`、`αU = 3`。
Concrete bridge with independent factors: `V = 1`, `K = 1`, `αN = 2`,
`αU = 3`. -/
def demoBridge : MatchedParameterBridge where
  V := 1
  K := 1
  αN := 2
  αU := 3
  V_pos := by norm_num
  K_pos := by norm_num
  αN_pos := by norm_num
  αU_pos := by norm_num

/-- 具体桥的非空性（中文）：存在一个 `MatchedParameterBridge` 实例。
Nonemptiness of the bridge: there is a term of `MatchedParameterBridge`. -/
theorem demoBridge_nonempty : Nonempty MatchedParameterBridge :=
  ⟨demoBridge⟩

/-- 在 `S = 1` 处左侧非竞争速率为 `1/4`（中文）。
At `S = 1` the left noncompetitive rate is `1/4`. -/
theorem demoBridge_leftRate_one : demoBridge.leftRate 1 = 1 / 4 := by
  norm_num [MatchedParameterBridge.leftRate, NCOMP.noncompetitiveRate, demoBridge]

/-- 在 `S = 1` 处右侧反竞争速率为 `1/4`（中文）：唯一交点
`S* = K(αN−1)/(αU−αN) = 1`。
At `S = 1` the right uncompetitive rate is `1/4`: the unique crossing point
`S* = K(αN−1)/(αU−αN) = 1`. -/
theorem demoBridge_rightRate_one : demoBridge.rightRate 1 = 1 / 4 := by
  norm_num [MatchedParameterBridge.rightRate, UNCOMP.uncompetitiveRate, demoBridge]

/-- 在 `S = 2` 处左侧为 `1/3`、右侧为 `2/7`（中文）：交点之后两侧分离。
At `S = 2` the left rate is `1/3` and the right rate is `2/7`: after the
crossing point the two sides separate. -/
theorem demoBridge_values_two :
    demoBridge.leftRate 2 = 1 / 3 ∧ demoBridge.rightRate 2 = 2 / 7 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftRate, MatchedParameterBridge.rightRate,
      NCOMP.noncompetitiveRate, UNCOMP.uncompetitiveRate, demoBridge]

/-- 单点不足的具体见证（中文）：`demoBridge` 在 `S = 1` 处两侧相等，但两个因子
都不是 `1`——单点读数相等不能确立未抑制。
Single reading is insufficient: on `demoBridge` the two rates agree at `S = 1`
although neither factor equals `1`. -/
theorem demo_single_point_insufficient :
    demoBridge.leftRate 1 = demoBridge.rightRate 1 ∧
      demoBridge.αN ≠ 1 ∧ demoBridge.αU ≠ 1 := by
  refine ⟨by rw [demoBridge_leftRate_one, demoBridge_rightRate_one], ?_, ?_⟩ <;>
    norm_num [demoBridge]

/-- 具体可区分见证（中文）：同一组 `(V,K,S) = (1,1,2)` 下，非竞争预言 `1/3`
与反竞争预言 `2/7` 不同。
Concrete distinguishability witness: at the same `(V,K,S) = (1,1,2)`, the
noncompetitive prediction `1/3` differs from the uncompetitive prediction
`2/7`. -/
theorem demo_distinguishable : demoBridge.leftRate 2 ≠ demoBridge.rightRate 2 := by
  rw [demoBridge_values_two.1, demoBridge_values_two.2]
  norm_num

/-- 具体桥上的主结果见证（中文）：`S = 1` 处相等（唯一交点），`S = 2` 处不等，
且两个因子都不等于 `1`。
Concrete instance of the main result: the two rates agree at `S = 1` (the
unique crossing point) and differ at `S = 2`, although neither factor equals
`1`. -/
theorem demo_Result :
    demoBridge.leftRate 1 = demoBridge.rightRate 1 ∧
      demoBridge.leftRate 2 ≠ demoBridge.rightRate 2 ∧
      demoBridge.αN = 2 ∧ demoBridge.αU = 3 :=
  ⟨by rw [demoBridge_leftRate_one, demoBridge_rightRate_one],
    demo_distinguishable, rfl, rfl⟩

/-- 具体匹配桥（中文）：`V = 1`、`K = 1`、`αN = αU = 2`。
Concrete matched bridge: `V = 1`, `K = 1`, `αN = αU = 2`. -/
def demoMatched : MatchedParameterBridge where
  V := 1
  K := 1
  αN := 2
  αU := 2
  V_pos := by norm_num
  K_pos := by norm_num
  αN_pos := by norm_num
  αU_pos := by norm_num

/-- 匹配因子 `α = 2` 下的三个值（中文）：`S = 1` 处左侧 `1/4`、右侧 `1/3`、
未抑制速率 `1/2`。
Three values at the matched factor `α = 2`: at `S = 1` the left rate is
`1/4`, the right rate `1/3`, and the uninhibited rate `1/2`. -/
theorem demoMatched_values :
    demoMatched.leftRate 1 = 1 / 4 ∧ demoMatched.rightRate 1 = 1 / 3 ∧
      demoMatched.uninhibitedRate 1 = 1 / 2 := by
  constructor
  · norm_num [MatchedParameterBridge.leftRate, NCOMP.noncompetitiveRate, demoMatched]
  · constructor
    · norm_num [MatchedParameterBridge.rightRate, UNCOMP.uncompetitiveRate, demoMatched]
    · norm_num [MatchedParameterBridge.uninhibitedRate, NCOMP.mmRate, demoMatched]

/-- 匹配因子下的中值位置（中文）：`1/4 < 1/3 < 1/2`。
Middle position at the matched factor: `1/4 < 1/3 < 1/2`. -/
theorem demoMatched_separation :
    demoMatched.leftRate 1 < demoMatched.rightRate 1 ∧
      demoMatched.rightRate 1 < demoMatched.uninhibitedRate 1 := by
  rw [demoMatched_values.1, demoMatched_values.2.1, demoMatched_values.2.2]
  norm_num

/-- 匹配因子下的表观参数（中文）：左表观对 `(1/2, 1)`，右表观对 `(1/2, 1/2)`；
表观最大速率相同，左侧表观 `K_m` 是右侧的 `2` 倍。
Apparent pairs at the matched factor: the left pair `(1/2, 1)`, the right pair
`(1/2, 1/2)`; the apparent maximum velocities coincide and the left apparent
`K_m` is twice the right one. -/
theorem demoMatched_apparent :
    demoMatched.leftApparentVmax = 1 / 2 ∧ demoMatched.leftApparentKm = 1 ∧
      demoMatched.rightApparentVmax = 1 / 2 ∧ demoMatched.rightApparentKm = 1 / 2 := by
  constructor
  · norm_num [MatchedParameterBridge.leftApparentVmax, NCOMP.apparentVmax, demoMatched]
  · constructor
    · norm_num [MatchedParameterBridge.leftApparentKm, NCOMP.apparentKm, demoMatched]
    · constructor
      · norm_num [MatchedParameterBridge.rightApparentVmax, UNCOMP.apparentVmax, demoMatched]
      · norm_num [MatchedParameterBridge.rightApparentKm, UNCOMP.apparentKm, demoMatched]

/-- 匹配因子下的缩放假定（中文）：`leftRate 1 = uninhibitedRate 1 / 2`。
Scaling at the matched factor: `leftRate 1 = uninhibitedRate 1 / 2`. -/
theorem demoMatched_scaling :
    demoMatched.leftRate 1 = demoMatched.uninhibitedRate 1 / 2 :=
  leftRate_eq_uninhibited_div demoMatched 1

/-- 未抑制重合的具体见证（中文）：`V = K = S = 1`、`α = 1` 时两侧速率都为 `1/2`。
Concrete uninhibited-coincidence witness: at `V = K = S = 1` and `α = 1`, both
rates equal `1/2`. -/
theorem demo_uninhibited :
    NCOMP.noncompetitiveRate 1 1 1 1 = 1 / 2 ∧
      UNCOMP.uncompetitiveRate 1 1 1 1 = 1 / 2 := by
  constructor <;>
    norm_num [NCOMP.noncompetitiveRate, UNCOMP.uncompetitiveRate]

/-- 族层面重写的具体见证（中文）：`V = 12`、`K = 2`、`S = 6`、`α = 4` 时，非竞争
速率等于 `V ↦ V/4`、`α = 1` 的反竞争速率（两者都是 `9/4`）。
Concrete family-reparametrization witness: at `V = 12`, `K = 2`, `S = 6`,
`α = 4`, the noncompetitive rate equals the uncompetitive rate with
`V ↦ V/4` and `α = 1` (both `9/4`). -/
theorem demo_family_rewrite :
    NCOMP.noncompetitiveRate 12 2 6 4 = UNCOMP.uncompetitiveRate (12 / 4) 2 6 1 ∧
      NCOMP.noncompetitiveRate 12 2 6 4 = 9 / 4 := by
  constructor <;>
    norm_num [NCOMP.noncompetitiveRate, UNCOMP.uncompetitiveRate]

/-- 具体反竞争机制（中文）：`Vmax = 12`、`Ks = 2`、`Ki = 4`、`I = 12`，故
`alpha = 4`；在 `S = 6` 处速率为 `36/13`。
Concrete uncompetitive mechanism: `Vmax = 12`, `Ks = 2`, `Ki = 4`, `I = 12`,
hence `alpha = 4`; the rate at `S = 6` is `36/13`. -/
noncomputable def demoMechanism : UNCOMP.RapidEquilibrium where
  substrateBinding :=
    { kForward := 2
      kReverse := 1
      kForward_pos := by norm_num
      kReverse_pos := by norm_num }
  inhibitorBinding :=
    { kForward := 4
      kReverse := 1
      kForward_pos := by norm_num
      kReverse_pos := by norm_num }
  Vmax := 12
  Vmax_pos := by norm_num
  I := 12
  I_nonneg := by norm_num

/-- 具体机制的底物常数 `Ks = 2`（中文）。
Substrate constant of the concrete mechanism: `Ks = 2`. -/
theorem demoMechanism_Ks : demoMechanism.Ks = 2 := by
  unfold UNCOMP.RapidEquilibrium.Ks demoMechanism
  norm_num [ChemLean.Kernel.PreEquilibriumApprox.K_eq]

/-- 具体机制的抑制因子 `alpha = 1 + 12/4 = 4`（中文）。
Inhibition factor of the concrete mechanism: `alpha = 1 + 12/4 = 4`. -/
theorem demoMechanism_Ki : demoMechanism.Ki = 4 := by
  unfold UNCOMP.RapidEquilibrium.Ki demoMechanism
  norm_num [ChemLean.Kernel.PreEquilibriumApprox.K_eq]

theorem demoMechanism_alpha : demoMechanism.alpha = 4 := by
  show 1 + demoMechanism.I / demoMechanism.Ki = 4
  rw [demoMechanism_Ki]
  norm_num [demoMechanism]

/-- 具体机制在 `S = 6` 处的速率为 `36/13`（中文）。
Rate of the concrete mechanism at `S = 6`: `36/13`. -/
theorem demoMechanism_rate_six : demoMechanism.rate 6 = 36 / 13 := by
  rw [demoMechanism.rate_eq_uncompetitiveRate 6 (by norm_num : (0 : ℝ) ≤ 6)]
  rw [demoMechanism_Ks, demoMechanism_alpha]
  norm_num [UNCOMP.uncompetitiveRate, demoMechanism]

/-- 机制转移的具体见证（中文）：具体机制在 `S = 6` 处的速率等于非竞争律
`(V,K,αN) = (6, 1/2, 2)` 的速率（两者都是 `36/13`）。
Concrete mechanism-transfer witness: the concrete mechanism's rate at `S = 6`
equals the noncompetitive law `(V,K,αN) = (6, 1/2, 2)` (both `36/13`). -/
theorem demo_mechanism_transfer :
    NCOMP.noncompetitiveRate 6 (1 / 2) 6 2 = demoMechanism.rate 6 := by
  rw [demoMechanism_rate_six]
  norm_num [NCOMP.noncompetitiveRate]

end Examples

end ChemRelation
