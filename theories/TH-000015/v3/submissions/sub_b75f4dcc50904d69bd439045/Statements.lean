/-
  ChemRelation — statements of the relation between TH-000015 Competitive
  Inhibition (namespace `COMP`) and TH-000022 Uncompetitive Inhibition
  (namespace `UNCOMP`).

  Main result / 主结果
  -------------------
  `ResultStatement` bundles eight groups of clauses.

  1. Shared parent / 共享母律: both card laws are one-parameter slices of the
     same mixed-inhibition parent `V·S/(α·K + β·S)` — the competitive law is the
     `β = 1` slice, the uncompetitive law is the `α = 1` slice — and the two
     slices are identical on `S ≥ 0` only at the uninhibited point.

  2. Distinguishability / 可区分性: on a matched-parameter bridge, the two rate
     functions are identical on `S ≥ 0` **iff** `αL = 1 ∧ αR = 1`.  A single
     reading at `S > 0` agrees iff `(αL − 1)·K = (αR − 1)·S`; when `αR ≠ 1` the
     agreement set in `S > 0` is the single point `K·(αL − 1)/(αR − 1)`.  Two
     exact readings at `S = K` and `S = 2K` already separate every parameter
     pair except the uninhibited one, while equality at `S = K` alone only
     says `αL = αR`.

  3. Crossing / 交叉结构: at a matched factor `α > 1` the competitive curve is
     below the uncompetitive one for `0 < S < K`, both equal `V/(1 + α)` at
     `S = K`, and the competitive curve is above for `S > K`; the two
     predictions differ by less than the factor `α`; both lie below the common
     uninhibited Michaelis–Menten rate.

  4. Apparent parameters / 表观参数: the left apparent pair is `(V, αL·K)` and
     the right one is `(V/αR, K/αR)`.  The left apparent `V_max` is invariant,
     the right apparent ratio `V_max/K_m` is invariant.  At a matched factor
     the left pair is `(α, α²)` times the right pair and the two pairs agree
     iff `α = 1`.

  5. Family coincidence / 族重合: each uncompetitive curve is a competitive
     curve with `α = 1` after `V ↦ V/α`, `K ↦ K/α`, and each competitive curve
     is an uncompetitive curve with `α = 1` after `K ↦ αK`.  This is a
     parameter-space rewrite, not a same-parameter equivalence.

  6. Reciprocal symmetry / 倒数对称: in normalized Lineweaver–Burk form
     `V/v_C = α·(K/S) + 1` and `V/v_U = (K/S) + α`, whence
     `1/v_C + 1/v_U = (1 + α)/v_MM` at a matched factor.

  7. Mechanism-level transfer / 机制级转移: for two rapid-equilibrium
     mechanisms sharing `V_max` and `K_s`, the rates agree at `S > 0` iff
     `(I_M/K_i^M)·K_s = (I_N/K_i^N)·S`.

  8. Card-level anchors / 卡片级锚点: the two observables satisfy the rate-law,
     apparent-parameter and upper-bound clauses of the two cards' primary
     declarations `COMP.competitive_inhibition_law` and
     `UNCOMP.uncompetitive_inhibition_law`.

  The concrete witnesses in `Examples` are nonempty: `demoBridge` (independent
  factors `3` and `2`) and `demoMatched` (matched factor `2`) evaluate both
  predictions at several substrate concentrations, and `demoMechanisms` evaluate
  two concrete mechanisms on both sides of the crossing point.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs

namespace ChemRelation

/-- 主结果陈述（中文）：两条卡片级速率律是同一混合抑制母律的不同切片；在
匹配的 `V`、`K` 与物理定义域 `S ≥ 0` 上，两侧速率函数恒等当且仅当两个
抑制因子都为 `1`；单个 `S > 0` 读数相等当且仅当 `(αL − 1)·K = (αR − 1)·S`；
`S = K` 与 `S = 2K` 两点测量即可区分除未抑制点外的所有参数；匹配因子
`α > 1` 时两曲线在 `S = K` 处交叉且相差不超过因子 `α`；表观参数对分别为
`(V, αL·K)` 与 `(V/αR, K/αR)`；两族速率律经参数重写后重合于 Michaelis–Menten
族，但这不是同参数等价；匹配因子下有倒数对称性 `1/v_C + 1/v_U = (1 + α)/v_MM`；
机制级速率在共享 `V_max`、`K_s` 时满足同一相等判据；两侧观测量满足各自卡片
主声明的条款。

Primary result statement: the two card-level rate laws are different slices of
one mixed-inhibition parent law.  On matched `V`, `K` and the physical domain
`S ≥ 0`, the rate functions are identical iff both inhibition factors equal `1`;
a single reading at `S > 0` agrees iff `(αL − 1)·K = (αR − 1)·S`; two
measurements at `S = K` and `S = 2K` distinguish every parameter pair except
the uninhibited point; at a matched factor `α > 1` the two curves cross at
`S = K` and differ by less than the factor `α`; the apparent pairs are
`(V, αL·K)` and `(V/αR, K/αR)`; the two rate-law families coincide with the
Michaelis–Menten family after a parameter rewrite, which is not a
same-parameter equivalence; at a matched factor the reciprocal symmetry
`1/v_C + 1/v_U = (1 + α)/v_MM` holds; the mechanism-level rates satisfy the
same agreement criterion when `V_max` and `K_s` are shared; and both observables
satisfy the clauses of their card's primary declaration. -/
structure ResultStatement : Prop where
  /-- **1.** 左端竞争性速率是混合抑制母律在 `β = 1` 的切片。
  The left competitive rate is the `β = 1` slice of the mixed parent. -/
  shared_parent_left : ∀ (V K S α : ℝ),
      COMP.competitiveRate V K S α = COMP.mixedRate V K S α 1
  /-- **1.** 右端反竞争性速率是混合抑制母律在 `α = 1` 的切片。
  The right uncompetitive rate is the `α = 1` slice of the mixed parent. -/
  shared_parent_right : ∀ (V K S α : ℝ),
      UNCOMP.uncompetitiveRate V K S α = UNCOMP.mixedRate V K S 1 α
  /-- **1.** 两侧混合抑制母律是同一公式。
  The two mixed-inhibition parent laws are the same formula. -/
  mixed_parent_agreement : ∀ (V K S α β : ℝ),
      COMP.mixedRate V K S α β = UNCOMP.mixedRate V K S α β
  /-- **1.** 两侧 Michaelis–Menten 速率是同一公式。
  The two Michaelis–Menten rate forms are the same formula. -/
  mmRate_agreement : ∀ (V K S : ℝ), COMP.mmRate V K S = UNCOMP.mmRate V K S
  /-- **1.** 母律的两条切片仅在未抑制点相交。
  The two slices of the parent meet only at the uninhibited point. -/
  slices_agree_iff_uninhibited : ∀ {V K αL αR : ℝ}, 0 < V → 0 < K → 0 < αL → 0 < αR →
      ((∀ S : ℝ, 0 ≤ S → COMP.mixedRate V K S αL 1 = UNCOMP.mixedRate V K S 1 αR) ↔
        (αL = 1 ∧ αR = 1))
  /-- **2.** 精确可区分性判据：速率函数在 `S ≥ 0` 上恒等当且仅当两个因子都为 `1`。
  Exact distinguishability criterion: agreement on `S ≥ 0` iff both factors are `1`. -/
  distinguishability_iff : ∀ (B : MatchedParameterBridge),
      (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔
        (B.αL = 1 ∧ B.αR = 1)
  /-- **2.** 单点相等判据。
  Single-point agreement criterion. -/
  point_agreement : ∀ (B : MatchedParameterBridge) {S : ℝ}, 0 < S →
      (B.leftRate S = B.rightRate S ↔ (B.αL - 1) * B.K = (B.αR - 1) * S)
  /-- **2.** 唯一交点：`αR ≠ 1` 时相等点唯一。
  Unique crossing point when `αR ≠ 1`. -/
  crossing_point : ∀ (B : MatchedParameterBridge), B.αR ≠ 1 → ∀ {S : ℝ}, 0 < S →
      (B.leftRate S = B.rightRate S ↔ S = B.K * (B.αL - 1) / (B.αR - 1))
  /-- **2.** `S = K` 处相等只说明 `αL = αR`。
  Agreement at `S = K` only says `αL = αR`. -/
  half_point_eq : ∀ (B : MatchedParameterBridge),
      (B.leftRate B.K = B.rightRate B.K) ↔ B.αL = B.αR
  /-- **2.** 两点判据：`S = K` 与 `S = 2K` 两处相等当且仅当两个因子都为 `1`。
  Two-point criterion: equality at `S = K` and `S = 2K` iff both factors are `1`. -/
  two_point_separation : ∀ (B : MatchedParameterBridge),
      (B.leftRate B.K = B.rightRate B.K ∧
        B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) ↔
          (B.αL = 1 ∧ B.αR = 1)
  /-- **3.** 匹配因子下的交叉结构：`α > 1` 时左侧在 `S < K` 严格更低、在 `S = K`
  相等且公共值为 `V/(1 + α)`、在 `S > K` 严格更高。
  Crossing structure at a matched factor `α > 1`. -/
  matched_crossing : ∀ (B : MatchedParameterBridge), B.αL = B.αR → 1 < B.αL →
      (∀ {S : ℝ}, 0 < S → (B.leftRate S < B.rightRate S ↔ S < B.K)) ∧
      (∀ {S : ℝ}, 0 < S → (B.rightRate S < B.leftRate S ↔ B.K < S)) ∧
      B.leftRate B.K = B.V / (1 + B.αL) ∧ B.rightRate B.K = B.V / (1 + B.αL)
  /-- **3.** 匹配因子下的因子界：两条预言相差不超过因子 `α`。
  Factor bound at a matched factor. -/
  matched_factor_bound : ∀ (B : MatchedParameterBridge), B.αL = B.αR → 1 < B.αL →
      ∀ {S : ℝ}, 0 < S →
        B.rightRate S / B.αL < B.leftRate S ∧ B.leftRate S < B.αL * B.rightRate S
  /-- **3.** 共同抑制效应：两条曲线都严格低于共同的未抑制速率。
  Both curves lie strictly below the common uninhibited rate. -/
  common_inhibitory_effect : ∀ (B : MatchedParameterBridge), B.αL = B.αR → 1 < B.αL →
      ∀ {S : ℝ}, 0 < S →
        B.leftRate S < B.uninhibitedRate S ∧ B.rightRate S < B.uninhibitedRate S
  /-- **4.** 两侧表观参数对 `(V, αL·K)` 与 `(V/αR, K/αR)`。
  The two apparent pairs `(V, αL·K)` and `(V/αR, K/αR)`. -/
  apparent_pairs : ∀ (B : MatchedParameterBridge),
      B.leftApparentVmax = B.V ∧ B.leftApparentKm = B.αL * B.K ∧
      B.rightApparentVmax = B.V / B.αR ∧ B.rightApparentKm = B.K / B.αR
  /-- **4.** 左侧表观参数比 `V/(αK)`。
  Left apparent ratio `V/(αK)`. -/
  left_apparent_ratio : ∀ (V K α : ℝ),
      COMP.apparentVmax V 1 / COMP.apparentKm K α 1 = V / (α * K)
  /-- **4.** 右侧表观参数比不变：`(V/α)/(K/α) = V/K`。
  Right apparent ratio invariant: `(V/α)/(K/α) = V/K`. -/
  right_apparent_ratio : ∀ {V K α : ℝ}, 0 < V → 0 < K → 0 < α →
      UNCOMP.apparentVmax V α / UNCOMP.apparentKm K 1 α = V / K
  /-- **4.** 匹配因子下左表观对是右表观对的 `(α, α²)` 倍。
  At a matched factor the left pair is `(α, α²)` times the right pair. -/
  matched_apparent_scale : ∀ (B : MatchedParameterBridge), B.αL = B.αR →
      B.leftApparentVmax = B.αR * B.rightApparentVmax ∧
      B.leftApparentKm = B.αR ^ 2 * B.rightApparentKm
  /-- **4.** 匹配因子下两侧表观参数对相等当且仅当 `α = 1`。
  At a matched factor the apparent pairs agree iff `α = 1`. -/
  apparent_pairs_iff : ∀ {V K α : ℝ}, 0 < V → 0 < α →
      ((COMP.apparentVmax V 1 = UNCOMP.apparentVmax V α ∧
        COMP.apparentKm K α 1 = UNCOMP.apparentKm K 1 α) ↔ α = 1)
  /-- **4.** 两侧表观 `K_m` 之积为 `K²`。
  The two apparent `K_m` multiply to `K²`. -/
  apparent_Km_product : ∀ {K α : ℝ}, α ≠ 0 →
      COMP.apparentKm K α 1 * UNCOMP.apparentKm K 1 α = K ^ 2
  /-- **5.** 族层面重写：两族速率律经参数重写后互相包含（非同参数等价）。
  Family-level rewrites (not same-parameter equivalences). -/
  family_coincidence : (∀ (V K S α : ℝ), α ≠ 0 →
      UNCOMP.uncompetitiveRate V K S α = COMP.competitiveRate (V / α) (K / α) S 1) ∧
    (∀ (V K S α : ℝ),
      COMP.competitiveRate V K S α = UNCOMP.uncompetitiveRate V (α * K) S 1)
  /-- **6.** 归一化倒数（Lineweaver–Burk）形式。
  Normalized reciprocal (Lineweaver–Burk) forms. -/
  normalized_reciprocal : ∀ {V K S α : ℝ}, 0 < V → 0 < K → 0 < S → 0 < α →
      V / COMP.competitiveRate V K S α = α * (K / S) + 1 ∧
      V / UNCOMP.uncompetitiveRate V K S α = K / S + α
  /-- **6.** 倒数对称性：`1/v_C + 1/v_U = (1 + α)/v_MM`。
  Reciprocal symmetry `1/v_C + 1/v_U = (1 + α)/v_MM`. -/
  reciprocal_symmetry : ∀ {V K S α : ℝ}, 0 < V → 0 < K → 0 < S → 0 < α →
      1 / COMP.competitiveRate V K S α + 1 / UNCOMP.uncompetitiveRate V K S α
        = (1 + α) / COMP.mmRate V K S
  /-- **7.** 机制级转移：共享 `V_max`、`K_s` 的两个机制满足同一相等判据。
  Mechanism-level transfer for two mechanisms sharing `V_max` and `K_s`. -/
  mechanism_transfer : ∀ (M : COMP.RapidEquilibrium) (N : UNCOMP.RapidEquilibrium),
      M.Vmax = N.Vmax → M.Ks = N.Ks → ∀ {S : ℝ}, 0 < S →
      (M.rate S = N.rate S ↔ (M.I / M.Ki) * M.Ks = (N.I / N.Ki) * S)
  /-- **8.** 左端卡片主声明 `COMP.competitive_inhibition_law` 在桥上的条款。
  Clauses of the left card's primary statement on the bridge. -/
  card_primary_left : ∀ (B : MatchedParameterBridge) {S : ℝ}, 0 < S →
      B.leftRate S = B.V * S / (B.αL * B.K + S) ∧ B.leftApparentVmax = B.V ∧
      B.leftApparentKm = B.αL * B.K ∧ B.leftRate S < B.V
  /-- **8.** 右端卡片主声明 `UNCOMP.uncompetitive_inhibition_law` 在桥上的条款。
  Clauses of the right card's primary statement on the bridge. -/
  card_primary_right : ∀ (B : MatchedParameterBridge) {S : ℝ}, 0 < S →
      B.rightRate S = B.V * S / (B.K + B.αR * S) ∧ B.rightApparentVmax = B.V / B.αR ∧
      B.rightApparentKm = B.K / B.αR ∧ B.rightRate S < B.rightApparentVmax

/-- 主结果（中文）：`ResultStatement` 成立。关系类型为可区分性（以匹配参数桥
为前提），不是等价：两族速率律只在未抑制点 `αL = αR = 1` 处同参数重合；
其余参数下稳态速率测量可以区分两种理论，匹配因子 `α > 1` 时两曲线恰在
`S = K` 处交叉。

Primary result: `ResultStatement` holds.  The relation is distinguishability
(conditional on the matched-parameter bridge), not equivalence: at the same
parameters the two rate-law families coincide only at the uninhibited point
`αL = αR = 1`; at every other parameter steady-state rate measurements
distinguish the theories, and at a matched factor `α > 1` the two curves cross
exactly at `S = K`. -/
theorem Result : ResultStatement where
  shared_parent_left := fun V K S α => competitive_slice V K S α
  shared_parent_right := fun V K S α => uncompetitive_slice V K S α
  mixed_parent_agreement := fun V K S α β => mixedRate_agreement V K S α β
  mmRate_agreement := fun V K S => mmRate_agreement V K S
  slices_agree_iff_uninhibited :=
    fun {V K αL αR} (hV : 0 < V) (hK : 0 < K) (hL : 0 < αL) (hR : 0 < αR) =>
      slices_agree_iff_uninhibited hV hK hL hR
  distinguishability_iff := fun B => agreement_iff B
  point_agreement := fun (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) =>
    point_agreement_iff B hS
  crossing_point := fun (B : MatchedParameterBridge) (hR : B.αR ≠ 1) {S : ℝ} (hS : 0 < S) =>
    crossing_point_iff B hR hS
  half_point_eq := fun B => half_point_eq_iff B
  two_point_separation := fun B => two_point_iff B
  matched_crossing := fun (B : MatchedParameterBridge) (hmatch : B.αL = B.αR) (hα : 1 < B.αL) =>
    ⟨fun {S : ℝ} (hS : 0 < S) => matched_lt_iff B hmatch hα hS,
      fun {S : ℝ} (hS : 0 < S) => matched_gt_iff B hmatch hα hS,
      leftRate_at_K B, by rw [rightRate_at_K B, hmatch]⟩
  matched_factor_bound := fun (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) {S : ℝ} (hS : 0 < S) => matched_factor_bound B hmatch hα hS
  common_inhibitory_effect := fun (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) {S : ℝ} (hS : 0 < S) => both_below_uninhibited B hmatch hα hS
  apparent_pairs := fun (B : MatchedParameterBridge) =>
    ⟨(left_apparent_pair B).1, (left_apparent_pair B).2,
      (right_apparent_pair B).1, (right_apparent_pair B).2⟩
  left_apparent_ratio := fun V K α => left_apparent_ratio V K α
  right_apparent_ratio := fun {V K α : ℝ} (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) =>
    right_apparent_ratio hV hK hα
  matched_apparent_scale := fun (B : MatchedParameterBridge) (hmatch : B.αL = B.αR) =>
    matched_apparent_scale B hmatch
  apparent_pairs_iff := fun {V K α : ℝ} (hV : 0 < V) (hα : 0 < α) =>
    ChemRelation.apparent_pairs_iff hV hα
  apparent_Km_product := fun {K α : ℝ} (hα : α ≠ 0) => apparent_Km_product hα
  family_coincidence :=
    ⟨fun (V K S α : ℝ) (hα : α ≠ 0) => uncompetitive_eq_competitive_one V K S α hα,
      fun (V K S α : ℝ) => competitive_eq_uncompetitive_one V K S α⟩
  normalized_reciprocal := fun {V K S α : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) => normalized_reciprocal hV hK hS hα
  reciprocal_symmetry := fun {V K S α : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) => reciprocal_symmetry hV hK hS hα
  mechanism_transfer := fun (M : COMP.RapidEquilibrium) (N : UNCOMP.RapidEquilibrium)
    (hV : M.Vmax = N.Vmax) (hK : M.Ks = N.Ks) {S : ℝ} (hS : 0 < S) =>
    mechanism_point_agreement M N hV hK hS
  card_primary_left := fun (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) =>
    ChemRelation.card_primary_left B hS
  card_primary_right := fun (B : MatchedParameterBridge) {S : ℝ} (hS : 0 < S) =>
    ChemRelation.card_primary_right B hS

/-! ## Named corollaries -/

/-- 未抑制共同速率（中文）：`α = 1` 时两条卡片级速率律都等于 `V·S/(K+S)`。

Common uninhibited rate: at `α = 1` both card-level rate laws equal
`V·S/(K+S)`. -/
theorem uninhibited_common_rate (V K S : ℝ) :
    COMP.competitiveRate V K S 1 = COMP.mmRate V K S ∧
      UNCOMP.uncompetitiveRate V K S 1 = COMP.mmRate V K S :=
  ⟨(uninhibited_coincidence V K S).2,
    (uninhibited_coincidence V K S).1.symm.trans (uninhibited_coincidence V K S).2⟩

/-- 可区分性（中文）：只要两个抑制因子不同时为 `1`，就存在 `S ≥ 0` 把两侧
速率分开。

Distinguishability: unless both inhibition factors equal one, some `S ≥ 0`
separates the two rates. -/
theorem distinguishability (B : MatchedParameterBridge)
    (h : ¬ (B.αL = 1 ∧ B.αR = 1)) :
    ∃ S : ℝ, 0 ≤ S ∧ B.leftRate S ≠ B.rightRate S := by
  by_contra hcon
  have hcon' : ∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S := by
    intro S hS
    by_contra hne
    exact hcon ⟨S, hS, hne⟩
  exact h ((agreement_iff B).mp hcon')

/-- 匹配因子判据（中文）：若两侧抑制因子相等，则速率函数恒等当且仅当该
公共因子为 `1`。

Matched-factor criterion: if the two inhibition factors are equal, the rate
functions are identical iff the common factor is `1`. -/
theorem matched_rate_equivalence (B : MatchedParameterBridge) (hmatch : B.αL = B.αR) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔ B.αL = 1 := by
  rw [agreement_iff B, and_iff_left_iff_imp]
  intro h1
  exact hmatch.symm.trans h1

/-- 相容性边界（中文）：`αL = αR = 1` 时两侧速率在整个 `S ≥ 0` 上重合。

Compatibility boundary: at `αL = αR = 1` the two rates coincide on all of `S ≥ 0`. -/
theorem boundary (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (h1 : B.αL = 1) : ∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S :=
  (matched_rate_equivalence B hmatch).mpr h1

/-- 排除点引理（中文）：匹配因子 `α > 1` 时，`S = K/2` 与 `S = 2K` 是两个具体的
分离点——前者左侧严格更低，后者右侧严格更低。

Exclusion points: at a matched factor `α > 1`, `S = K/2` and `S = 2K` are two
concrete separating points — the left rate is strictly lower at the first and
strictly higher at the second. -/
theorem exclusion_point (B : MatchedParameterBridge) (hmatch : B.αL = B.αR)
    (hα : 1 < B.αL) :
    0 ≤ B.K / 2 ∧ B.leftRate (B.K / 2) < B.rightRate (B.K / 2) ∧
      0 ≤ 2 * B.K ∧ B.rightRate (2 * B.K) < B.leftRate (2 * B.K) := by
  have hK2 : 0 < B.K / 2 := by nlinarith [B.K_pos]
  refine ⟨le_of_lt hK2, ?_, le_of_lt (two_K_pos B), ?_⟩
  · exact (matched_lt_iff B hmatch hα hK2).mpr (by nlinarith [B.K_pos])
  · exact (matched_gt_iff B hmatch hα (two_K_pos B)).mpr (by nlinarith [B.K_pos])

/-- 交叉值（中文）：匹配因子下两侧速率在 `S = K` 处都等于 `V/(1 + α)`。

Crossing value: at a matched factor both rates equal `V/(1 + α)` at `S = K`. -/
theorem crossing_value (B : MatchedParameterBridge) (hmatch : B.αL = B.αR) :
    B.leftRate B.K = B.V / (1 + B.αL) ∧ B.rightRate B.K = B.V / (1 + B.αL) := by
  constructor
  · exact leftRate_at_K B
  · rw [rightRate_at_K B, hmatch]

/-! ## Concrete witnesses -/

namespace Examples

/-- 具体桥（独立因子，中文）：`V = 1`、`K = 1`、`αL = 3`、`αR = 2`。

Concrete bridge with independent factors: `V = 1`, `K = 1`, `αL = 3`, `αR = 2`. -/
def demoBridge : MatchedParameterBridge where
  V := 1
  K := 1
  αL := 3
  αR := 2
  V_pos := by norm_num
  K_pos := by norm_num
  αL_pos := by norm_num
  αR_pos := by norm_num

/-- 具体桥的非空性（中文）：存在一个 `MatchedParameterBridge` 实例。

Nonemptiness of the bridge: there is a term of `MatchedParameterBridge`. -/
theorem demoBridge_nonempty : Nonempty MatchedParameterBridge :=
  ⟨demoBridge⟩

/-- 在 `S = 1` 处左侧竞争性速率为 `1/4`（中文）。
At `S = 1` the left competitive rate is `1/4`. -/
theorem demoBridge_leftRate_one : demoBridge.leftRate 1 = 1 / 4 := by
  norm_num [MatchedParameterBridge.leftRate, COMP.competitiveRate, demoBridge]

/-- 在 `S = 1` 处右侧反竞争性速率为 `1/3`（中文）。
At `S = 1` the right uncompetitive rate is `1/3`. -/
theorem demoBridge_rightRate_one : demoBridge.rightRate 1 = 1 / 3 := by
  norm_num [MatchedParameterBridge.rightRate, UNCOMP.uncompetitiveRate, demoBridge]

/-- 在 `S = 2` 处两侧速率都为 `2/5`（中文）：唯一交点 `S* = K(αL−1)/(αR−1) = 2`。
At `S = 2` both rates are `2/5`: the unique crossing point
`S* = K(αL−1)/(αR−1) = 2`. -/
theorem demoBridge_crossing :
    demoBridge.leftRate 2 = 2 / 5 ∧ demoBridge.rightRate 2 = 2 / 5 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftRate, MatchedParameterBridge.rightRate,
      COMP.competitiveRate, UNCOMP.uncompetitiveRate, demoBridge]

/-- 在 `S = 4` 处左侧为 `4/7`、右侧为 `4/9`（中文）：交点之后左侧更高。
At `S = 4` the left rate is `4/7` and the right rate is `4/9`. -/
theorem demoBridge_above :
    demoBridge.leftRate 4 = 4 / 7 ∧ demoBridge.rightRate 4 = 4 / 9 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftRate, MatchedParameterBridge.rightRate,
      COMP.competitiveRate, UNCOMP.uncompetitiveRate, demoBridge]

/-- 单点不足的具体见证（中文）：`demoBridge` 在 `S = 2` 处两侧相等，但两个因子
都不是 `1`——单点读数相等不能确立未抑制。

Single reading is insufficient: on `demoBridge` the two rates agree at `S = 2`
although neither factor equals `1`. -/
theorem demo_single_point_insufficient :
    demoBridge.leftRate 2 = demoBridge.rightRate 2 ∧ demoBridge.αL ≠ 1 ∧ demoBridge.αR ≠ 1 := by
  refine ⟨demoBridge_crossing.1.trans demoBridge_crossing.2.symm, ?_, ?_⟩ <;>
    norm_num [demoBridge]

/-- 具体可区分见证（中文）：同一组 `(V,K,S) = (1,1,1)` 下，竞争性预言 `1/4`
与反竞争性预言 `1/3` 不同。

Concrete distinguishability witness: at the same `(V,K,S) = (1,1,1)`, the
competitive prediction `1/4` differs from the uncompetitive prediction `1/3`. -/
theorem demo_distinguishable : demoBridge.leftRate 1 ≠ demoBridge.rightRate 1 := by
  rw [demoBridge_leftRate_one, demoBridge_rightRate_one]
  norm_num

/-- 具体匹配桥（中文）：`V = 1`、`K = 1`、`αL = αR = 2`。

Concrete matched bridge: `V = 1`, `K = 1`, `αL = αR = 2`. -/
def demoMatched : MatchedParameterBridge where
  V := 1
  K := 1
  αL := 2
  αR := 2
  V_pos := by norm_num
  K_pos := by norm_num
  αL_pos := by norm_num
  αR_pos := by norm_num

/-- 匹配因子 `α = 2` 下交点之前（中文）：`S = 1/2` 处左侧 `1/5` 低于右侧 `1/4`。

Before the crossing at matched `α = 2`: at `S = 1/2` the left rate `1/5` is
below the right rate `1/4`. -/
theorem demo_matched_below :
    demoMatched.leftRate (1 / 2) = 1 / 5 ∧ demoMatched.rightRate (1 / 2) = 1 / 4 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftRate, MatchedParameterBridge.rightRate,
      COMP.competitiveRate, UNCOMP.uncompetitiveRate, demoMatched]

/-- 匹配因子 `α = 2` 下的交点（中文）：`S = K = 1` 处两侧都等于 `V/(1+α) = 1/3`。

The crossing at matched `α = 2`: at `S = K = 1` both rates equal
`V/(1+α) = 1/3`. -/
theorem demo_matched_at_K :
    demoMatched.leftRate 1 = 1 / 3 ∧ demoMatched.rightRate 1 = 1 / 3 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftRate, MatchedParameterBridge.rightRate,
      COMP.competitiveRate, UNCOMP.uncompetitiveRate, demoMatched]

/-- 匹配因子 `α = 2` 下交点之后（中文）：`S = 2` 处左侧 `1/2` 高于右侧 `2/5`。

After the crossing at matched `α = 2`: at `S = 2` the left rate `1/2` is above
the right rate `2/5`. -/
theorem demo_matched_above :
    demoMatched.leftRate 2 = 1 / 2 ∧ demoMatched.rightRate 2 = 2 / 5 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftRate, MatchedParameterBridge.rightRate,
      COMP.competitiveRate, UNCOMP.uncompetitiveRate, demoMatched]

/-- 匹配因子 `α = 2` 下因子界的具体值（中文）：`S = 1` 处
`rightRate/α = 1/6 < leftRate = 1/3 < α·rightRate = 2/3`。

The factor bound at matched `α = 2`: at `S = 1`,
`rightRate/α = 1/6 < leftRate = 1/3 < α·rightRate = 2/3`. -/
theorem demo_matched_bound :
    demoMatched.rightRate 1 / 2 = 1 / 6 ∧ 2 * demoMatched.rightRate 1 = 2 / 3 := by
  constructor <;>
    norm_num [MatchedParameterBridge.rightRate, UNCOMP.uncompetitiveRate, demoMatched]

/-- 匹配因子下的表观参数对（中文）：左表观对 `(1, 2)` 是右表观对 `(1/2, 1/2)`
的 `(2, 4)` 倍。

Apparent pairs at the matched factor: the left pair `(1, 2)` is `(2, 4)` times
the right pair `(1/2, 1/2)`. -/
theorem demo_matched_apparent :
    demoMatched.leftApparentVmax = 1 ∧ demoMatched.leftApparentKm = 2 ∧
      demoMatched.rightApparentVmax = 1 / 2 ∧ demoMatched.rightApparentKm = 1 / 2 := by
  constructor <;>
    norm_num [MatchedParameterBridge.leftApparentVmax, MatchedParameterBridge.leftApparentKm,
      MatchedParameterBridge.rightApparentVmax, MatchedParameterBridge.rightApparentKm,
      COMP.apparentVmax, COMP.apparentKm, UNCOMP.apparentVmax, UNCOMP.apparentKm, demoMatched]

/-- 未抑制重合的具体见证（中文）：`V = K = S = 1`、`α = 1` 时两侧速率都为 `1/2`。

Concrete uninhibited-coincidence witness: at `V = K = S = 1` and `α = 1`, both
rates equal `1/2`. -/
theorem demo_uninhibited :
    COMP.competitiveRate 1 1 1 1 = 1 / 2 ∧ UNCOMP.uncompetitiveRate 1 1 1 1 = 1 / 2 := by
  constructor <;> norm_num [COMP.competitiveRate, UNCOMP.uncompetitiveRate]

/-- 倒数对称性的具体见证（中文）：`V = K = S = 1`、`α = 2` 时
`1/v_C + 1/v_U = 3 + 3 = 6 = 3/(1/2)`。

Concrete reciprocal-symmetry witness: at `V = K = S = 1`, `α = 2`,
`1/v_C + 1/v_U = 3 + 3 = 6 = 3/(1/2)`. -/
theorem demo_reciprocal :
    1 / COMP.competitiveRate 1 1 1 2 + 1 / UNCOMP.uncompetitiveRate 1 1 1 2 = 6 ∧
      (1 + 2) / COMP.mmRate 1 1 1 = 6 := by
  constructor <;> norm_num [COMP.competitiveRate, UNCOMP.uncompetitiveRate, COMP.mmRate]

/-- 归一化倒数形式的具体见证（中文）：`V/v_C = 2·1 + 1 = 3`、`V/v_U = 1 + 2 = 3`。

Concrete normalized-reciprocal witness: `V/v_C = 2·1 + 1 = 3` and
`V/v_U = 1 + 2 = 3`. -/
theorem demo_normalized_reciprocal :
    1 / COMP.competitiveRate 1 1 1 2 = 2 * (1 / 1) + 1 ∧
      1 / UNCOMP.uncompetitiveRate 1 1 1 2 = 1 / 1 + 2 := by
  constructor <;> norm_num [COMP.competitiveRate, UNCOMP.uncompetitiveRate]

/-- 表观参数缩放的具体见证（中文）：`V = 2`、`K = 3`、`α = 4` 时，左表观对为
`(2, 12)`，右表观对为 `(1/2, 3/4)`，逐分量为 `4` 倍与 `16` 倍。

Concrete apparent-parameter scaling witness: at `V = 2`, `K = 3`, `α = 4`, the
left apparent pair is `(2, 12)`, the right apparent pair is `(1/2, 3/4)`, i.e.
`4` and `16` times the right components. -/
theorem demo_apparent :
    COMP.apparentVmax 2 1 = 4 * UNCOMP.apparentVmax 2 4 ∧
      COMP.apparentKm 3 4 1 = 16 * UNCOMP.apparentKm 3 1 4 := by
  constructor <;>
    norm_num [COMP.apparentVmax, UNCOMP.apparentVmax, COMP.apparentKm, UNCOMP.apparentKm]

/-- 表观 `K_m` 之积的具体见证（中文）：`12 · 3/4 = 9 = 3²`。

Concrete apparent-`K_m` product witness: `12 · 3/4 = 9 = 3²`. -/
theorem demo_Km_product : COMP.apparentKm 3 4 1 * UNCOMP.apparentKm 3 1 4 = 9 := by
  norm_num [COMP.apparentKm, UNCOMP.apparentKm]

/-- 族层面重写的具体见证（中文）：`V = 12`、`K = 2`、`S = 6`、`α = 4` 时，反竞争性
速率等于 `V ↦ V/4`、`K ↦ K/4`、`α = 1` 的竞争性速率（两者都是 `36/13`）。

Concrete family-reparametrization witness: at `V = 12`, `K = 2`, `S = 6`,
`α = 4`, the uncompetitive rate equals the competitive rate with
`V ↦ V/4`, `K ↦ K/4` and `α = 1` (both `36/13`). -/
theorem demo_reparametrization :
    UNCOMP.uncompetitiveRate 12 2 6 4 = COMP.competitiveRate (12 / 4) (2 / 4) 6 1 ∧
      UNCOMP.uncompetitiveRate 12 2 6 4 = 36 / 13 := by
  constructor <;> norm_num [COMP.competitiveRate, UNCOMP.uncompetitiveRate]

/-! ### Two concrete mechanisms on both sides of the crossing point -/

open ChemLean.Kernel

/-- 底物结合平衡（中文）：`k_forward = 1`、`k_reverse = 1/2`，故 `K_s = 2`。

Substrate binding equilibrium with `k_forward = 1`, `k_reverse = 1/2`, so
`K_s = 2`. -/
noncomputable def demoSubstrateBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 2
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- 抑制剂结合平衡（中文）：`k_forward = 1`、`k_reverse = 1/4`，故 `K_i = 4`。

Inhibitor binding equilibrium with `k_forward = 1`, `k_reverse = 1/4`, so
`K_i = 4`. -/
noncomputable def demoInhibitorBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 4
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- 具体竞争性机制（中文）：`V_max = 12`、`I = 12`、`K_s = 2`、`K_i = 4`，
故 `α = 4`。

Concrete competitive mechanism: `V_max = 12`, `I = 12`, `K_s = 2`, `K_i = 4`,
hence `α = 4`. -/
noncomputable def demoCompetitiveMechanism : COMP.RapidEquilibrium where
  substrateBinding := demoSubstrateBinding
  inhibitorBinding := demoInhibitorBinding
  Vmax := 12
  Vmax_pos := by norm_num
  I := 12
  I_nonneg := by norm_num

/-- 具体反竞争性机制（中文）：`V_max = 12`、`I = 12`、`K_s = 2`、`K_i = 4`，
故 `α = 4`。

Concrete uncompetitive mechanism: `V_max = 12`, `I = 12`, `K_s = 2`, `K_i = 4`,
hence `α = 4`. -/
noncomputable def demoUncompetitiveMechanism : UNCOMP.RapidEquilibrium where
  substrateBinding := demoSubstrateBinding
  inhibitorBinding := demoInhibitorBinding
  Vmax := 12
  Vmax_pos := by norm_num
  I := 12
  I_nonneg := by norm_num

/-- 两个具体机制共享 `V_max = 12` 与 `K_s = 2`（中文）。

The two concrete mechanisms share `V_max = 12` and `K_s = 2`. -/
theorem demoMechanisms_shared :
    demoCompetitiveMechanism.Vmax = demoUncompetitiveMechanism.Vmax ∧
      demoCompetitiveMechanism.Ks = 2 ∧ demoUncompetitiveMechanism.Ks = 2 := by
  constructor
  · rfl
  · constructor
    · unfold COMP.RapidEquilibrium.Ks demoCompetitiveMechanism demoSubstrateBinding
      norm_num [PreEquilibriumApprox.K_eq]
    · unfold UNCOMP.RapidEquilibrium.Ks demoUncompetitiveMechanism demoSubstrateBinding
      norm_num [PreEquilibriumApprox.K_eq]

/-- 两个具体机制的速率（中文）：`α = 4`、`K_s = 2`，交点 `S* = K_s = 2`，
公共值 `V_max/(1 + α) = 12/5`；交点之前 `S = 1` 处左侧 `4/3` 低于右侧 `2`，
交点之后 `S = 4` 处左侧 `4` 高于右侧 `8/3`。

Rates of the two concrete mechanisms: `α = 4`, `K_s = 2`, crossing point
`S* = K_s = 2` with common value `V_max/(1 + α) = 12/5`; before it, at `S = 1`,
the competitive rate `4/3` is below the uncompetitive rate `2`; after it, at
`S = 4`, the competitive rate `4` is above the uncompetitive rate `8/3`. -/
theorem demoMechanisms_rates :
    demoCompetitiveMechanism.rate 1 = 4 / 3 ∧ demoUncompetitiveMechanism.rate 1 = 2 ∧
      demoCompetitiveMechanism.rate 2 = 12 / 5 ∧
      demoUncompetitiveMechanism.rate 2 = 12 / 5 ∧
      demoCompetitiveMechanism.rate 4 = 4 ∧ demoUncompetitiveMechanism.rate 4 = 8 / 3 := by
  have hC := demoCompetitiveMechanism.rate_eq_competitiveRate
  have hU := demoUncompetitiveMechanism.rate_eq_uncompetitiveRate
  obtain ⟨hV, hKC, hKU⟩ := demoMechanisms_shared
  have hαC : demoCompetitiveMechanism.alpha = 4 := by
    unfold COMP.RapidEquilibrium.alpha COMP.alphaOfInhibitor
    have hKi : demoCompetitiveMechanism.Ki = 4 := by
      unfold COMP.RapidEquilibrium.Ki demoCompetitiveMechanism demoInhibitorBinding
      norm_num [PreEquilibriumApprox.K_eq]
    rw [hKi]
    norm_num [demoCompetitiveMechanism]
  have hαU : demoUncompetitiveMechanism.alpha = 4 := by
    unfold UNCOMP.RapidEquilibrium.alpha
    have hKi : demoUncompetitiveMechanism.Ki = 4 := by
      unfold UNCOMP.RapidEquilibrium.Ki demoUncompetitiveMechanism demoInhibitorBinding
      norm_num [PreEquilibriumApprox.K_eq]
    rw [hKi]
    norm_num [demoUncompetitiveMechanism]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC 1 (by norm_num), hKC, hαC]
    norm_num [COMP.competitiveRate, demoCompetitiveMechanism]
  · rw [hU 1 (by norm_num), hKU, hαU]
    norm_num [UNCOMP.uncompetitiveRate, demoUncompetitiveMechanism]
  · rw [hC 2 (by norm_num), hKC, hαC]
    norm_num [COMP.competitiveRate, demoCompetitiveMechanism]
  · rw [hU 2 (by norm_num), hKU, hαU]
    norm_num [UNCOMP.uncompetitiveRate, demoUncompetitiveMechanism]
  · rw [hC 4 (by norm_num), hKC, hαC]
    norm_num [COMP.competitiveRate, demoCompetitiveMechanism]
  · rw [hU 4 (by norm_num), hKU, hαU]
    norm_num [UNCOMP.uncompetitiveRate, demoUncompetitiveMechanism]

/-- 主结果的具体实例（中文）：在 `demoBridge` 上，两侧速率在 `S = 1` 处不同且
左值为 `1/4`；这排除了空前提上的假证明。

Concrete instance of the main result: on `demoBridge` the two rates differ at
`S = 1` and the left value is `1/4`; this rules out a vacuous proof. -/
theorem demo_Result :
    demoBridge.leftRate 1 ≠ demoBridge.rightRate 1 ∧ demoBridge.leftRate 1 = 1 / 4 :=
  ⟨demo_distinguishable, demoBridge_leftRate_one⟩

end Examples

end ChemRelation
