/-
  ChemRelation — proofs for the distinguishability exploration between
  TH-000015 (Competitive Inhibition, namespace `COMP`) and
  TH-000019 (Noncompetitive Inhibition, namespace `NCOMP`).

  Proved content / 已证明内容:

  * `mixedRate_agreement` — the two accepted mixed-inhibition parents are the
    same formula `V·S/(α·K + β·S)`.
  * `noncompetitive_eq_competitive_one` / `competitive_eq_noncompetitive_one`
    — family-level reparametrization: the pure noncompetitive law is the
    competitive law at `α = 1` with `V ↦ V/α`, and the competitive law is the
    noncompetitive law at `α = 1` with `K ↦ α·K`.  This is a parameter-space
    coincidence, not a same-parameter equivalence.
  * `uninhibited_left_eq_right` / `uninhibited_left_eq_mm` — at `α = 1` both
    card laws reduce to the uninhibited Michaelis–Menten law.
  * `agreement_iff` — the exact distinguishability criterion for independent
    inhibition factors: the two rate functions agree on `S ≥ 0` **iff**
    `αL = 1 ∧ αR = 1`.
  * `two_point_iff` — measuring the rate at `S = K` and `S = 2K` already
    separates every non-degenerate parameter pair.
  * `half_point_eq_iff` — at `S = K` the two predictions are `V/(αL+1)` and
    `V/(2αR)`; equality is the line `αL + 1 = 2αR`, so a single half-point
    measurement is not sufficient when the factors are independent.
  * `one_point_not_sufficient` — concrete bridge `(V,K,αL,αR) =
    (1,1,3,2)` where the `S = K` rates agree but the functions differ.
  * `apparent_parameters_scale` — at matched inhibition factor `αL = αR = α`,
    the competitive apparent pair `(V, αK)` is exactly `α` times the
    noncompetitive apparent pair `(V/α, K)` componentwise.
  * `distinguishable_of_not_uninhibited` — a positive distinguishability
    statement: unless both factors equal one, some `S ≥ 0` separates them.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Definitions

namespace ChemRelation

/-! ## The shared mixed-inhibition parent -/

/-- 两侧混合抑制母律是同一个公式（中文）：`COMP.mixedRate` 与
`NCOMP.mixedRate` 都等于 `V·S/(α·K + β·S)`。

The two mixed-inhibition parent laws are the same formula:
`COMP.mixedRate` and `NCOMP.mixedRate` both equal `V·S/(α·K + β·S)`. -/
theorem mixedRate_agreement (V K S α β : ℝ) :
    COMP.mixedRate V K S α β = NCOMP.mixedRate V K S α β := by
  unfold COMP.mixedRate NCOMP.mixedRate
  ring

/-- 左端竞争性速率是混合抑制母律在 `β = 1` 的切片（中文），引用已接受的
`COMP.competitiveRate_eq_mixedRate`。

The left competitive rate is the `β = 1` slice of the mixed parent law,
citing the accepted `COMP.competitiveRate_eq_mixedRate`. -/
theorem competitive_slice (V K S α : ℝ) :
    COMP.competitiveRate V K S α = COMP.mixedRate V K S α 1 :=
  COMP.competitiveRate_eq_mixedRate V K S α

/-- 右端纯非竞争速率是混合抑制母律在对角线 `α = β` 的切片（中文），引用
已接受的 `NCOMP.mixedRate_diag_eq_noncompetitiveRate`。

The right pure noncompetitive rate is the diagonal `α = β` slice of the mixed
parent law, citing the accepted
`NCOMP.mixedRate_diag_eq_noncompetitiveRate`. -/
theorem noncompetitive_slice {V K S α : ℝ} (hα : 0 < α) (hK : 0 < K) (hS : 0 < S) :
    NCOMP.noncompetitiveRate V K S α = NCOMP.mixedRate V K S α α :=
  (NCOMP.mixedRate_diag_eq_noncompetitiveRate V K S α (ne_of_gt hα)
    (ne_of_gt (add_pos hK hS))).symm

/-! ## Family-level reparametrization (parameter-space coincidence) -/

/-- 族层面重参数化（中文）：纯非竞争速率等于“无抑制”竞争性速率在
`V ↦ V/α` 下的重写。注意右侧的竞争性因子被固定为 `1`，因此这是参数空间
的重写，不是同参数等价。

Family-level reparametrization: the pure noncompetitive rate is the
`α = 1` competitive rate with `V ↦ V/α`.  The competitive factor is fixed to
`1`, so this is a parameter-space rewrite, not a same-parameter equivalence. -/
theorem noncompetitive_eq_competitive_one (V K S α : ℝ) :
    NCOMP.noncompetitiveRate V K S α = COMP.competitiveRate (V / α) K S 1 := by
  unfold NCOMP.noncompetitiveRate COMP.competitiveRate
  ring

/-- 族层面重参数化（中文）：竞争性速率等于“无抑制”非竞争性速率在
`K ↦ α·K` 下的重写。同样不是同参数等价。

Family-level reparametrization: the competitive rate is the `α = 1`
noncompetitive rate with `K ↦ α·K`.  Again not a same-parameter equivalence. -/
theorem competitive_eq_noncompetitive_one (V K S α : ℝ) :
    COMP.competitiveRate V K S α = NCOMP.noncompetitiveRate V (α * K) S 1 := by
  unfold COMP.competitiveRate NCOMP.noncompetitiveRate
  ring

/-! ## The uninhibited boundary `α = 1` -/

/-- 在 `α = 1` 处两侧速率律相等（中文）：竞争性与非竞争性预言都退化为
同一个未抑制速率。

At `α = 1` the two card laws coincide: both predictions reduce to the same
uninhibited rate. -/
theorem uninhibited_left_eq_right (V K S : ℝ) :
    COMP.competitiveRate V K S 1 = NCOMP.noncompetitiveRate V K S 1 := by
  unfold COMP.competitiveRate NCOMP.noncompetitiveRate
  ring

/-- 在 `α = 1` 处竞争性速率等于未抑制 Michaelis–Menten 速率（中文），
引用已接受的 `COMP.competitiveRate_one_eq_mmRate`。

At `α = 1` the competitive rate equals the uninhibited Michaelis–Menten rate,
citing the accepted `COMP.competitiveRate_one_eq_mmRate`. -/
theorem uninhibited_left_eq_mm (V K S : ℝ) :
    COMP.competitiveRate V K S 1 = COMP.mmRate V K S :=
  COMP.competitiveRate_one_eq_mmRate V K S

/-- 在 `α = 1` 处非竞争性速率等于未抑制 Michaelis–Menten 速率（中文），
由定义展开得到。

At `α = 1` the noncompetitive rate equals the uninhibited Michaelis–Menten
rate, by unfolding the definitions. -/
theorem uninhibited_right_eq_mm (V K S : ℝ) :
    NCOMP.noncompetitiveRate V K S 1 = COMP.mmRate V K S := by
  unfold NCOMP.noncompetitiveRate COMP.mmRate
  ring

/-! ## Apparent Michaelis–Menten forms of the two bridge observables -/

/-- 左端桥速率是表观 Michaelis–Menten 形式 `mmRate V (αL·K)`（中文）。

The left bridge rate is the apparent Michaelis–Menten form
`mmRate V (αL·K)`. -/
theorem leftRate_eq_mm (B : RateLawBridge) (S : ℝ) :
    B.leftRate S = COMP.mmRate B.V (B.αL * B.K) S := by
  unfold RateLawBridge.leftRate COMP.competitiveRate COMP.mmRate
  ring

/-- 右端桥速率是表观 Michaelis–Menten 形式 `mmRate (V/αR) K`（中文）。

The right bridge rate is the apparent Michaelis–Menten form
`mmRate (V/αR) K`. -/
theorem rightRate_eq_mm (B : RateLawBridge) (S : ℝ) :
    B.rightRate S = COMP.mmRate (B.V / B.αR) B.K S := by
  unfold RateLawBridge.rightRate NCOMP.noncompetitiveRate COMP.mmRate
  ring

/-! ## Values at `S = K` and `S = 2K` -/

/-- 在 `S = K` 处左端速率为 `V/(αL+1)`（中文）。

At `S = K` the left rate is `V/(αL+1)`. -/
theorem leftRate_at_K (B : RateLawBridge) :
    B.leftRate B.K = B.V / (B.αL + 1) := by
  unfold RateLawBridge.leftRate COMP.competitiveRate
  have h : B.αL * B.K + B.K = (B.αL + 1) * B.K := by ring
  rw [h]
  field_simp [ne_of_gt B.K_pos]

/-- 在 `S = K` 处右端速率为 `V/(2αR)`（中文）。

At `S = K` the right rate is `V/(2αR)`. -/
theorem rightRate_at_K (B : RateLawBridge) :
    B.rightRate B.K = B.V / (2 * B.αR) := by
  unfold RateLawBridge.rightRate NCOMP.noncompetitiveRate
  have h : B.K + B.K = 2 * B.K := by ring
  rw [h]
  field_simp [ne_of_gt B.K_pos, ne_of_gt B.αR_pos]

/-- 在 `S = 2K` 处左端速率为 `2V/(αL+2)`（中文）。

At `S = 2K` the left rate is `2V/(αL+2)`. -/
theorem leftRate_at_twoK (B : RateLawBridge) :
    B.leftRate (2 * B.K) = 2 * B.V / (B.αL + 2) := by
  unfold RateLawBridge.leftRate COMP.competitiveRate
  have h : B.αL * B.K + 2 * B.K = (B.αL + 2) * B.K := by ring
  rw [h]
  field_simp [ne_of_gt B.K_pos]

/-- 在 `S = 2K` 处右端速率为 `2V/(3αR)`（中文）。

At `S = 2K` the right rate is `2V/(3αR)`. -/
theorem rightRate_at_twoK (B : RateLawBridge) :
    B.rightRate (2 * B.K) = 2 * B.V / (3 * B.αR) := by
  unfold RateLawBridge.rightRate NCOMP.noncompetitiveRate
  have h : B.K + 2 * B.K = 3 * B.K := by ring
  rw [h]
  field_simp [ne_of_gt B.K_pos, ne_of_gt B.αR_pos]

/-- 单点半饱和判据（中文）：在 `S = K` 处两侧速率相等当且仅当
`αL + 1 = 2αR`。当两侧因子相等时这退化为 `α = 1`。

Single-point half-saturation criterion: at `S = K` the two rates agree iff
`αL + 1 = 2αR`.  When the two factors are equal this reduces to `α = 1`. -/
theorem half_point_eq_iff (B : RateLawBridge) :
    B.leftRate B.K = B.rightRate B.K ↔ B.αL + 1 = 2 * B.αR := by
  constructor
  · intro h
    rw [leftRate_at_K, rightRate_at_K] at h
    have hd1 : B.αL + 1 ≠ 0 := ne_of_gt (by linarith [B.αL_pos])
    have hd2 : 2 * B.αR ≠ 0 := ne_of_gt (by linarith [B.αR_pos])
    rw [div_eq_div_iff hd1 hd2] at h
    have := mul_left_cancel₀ (ne_of_gt B.V_pos) h
    linarith
  · intro h
    rw [leftRate_at_K, rightRate_at_K, h]

/-! ## The exact distinguishability criterion -/

/-- 精确可区分性判据（中文）：对任意正参数桥，两侧速率函数在物理定义域
`S ≥ 0` 上恒等，当且仅当两个抑制因子都等于 `1`。若任一因子不为 `1`，
存在 `S ≥ 0` 使两侧预言不同；由 `two_point_iff`，`S = K` 与 `S = 2K`
两次测量即可区分。

Exact distinguishability criterion: for every positive parameter bridge, the
two rate functions agree on the physical domain `S ≥ 0` iff both inhibition
factors equal `1`.  If either factor differs from `1`, some `S ≥ 0` separates
them; by `two_point_iff`, measurements at `S = K` and `S = 2K` suffice. -/
theorem agreement_iff (B : RateLawBridge) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔
      (B.αL = 1 ∧ B.αR = 1) := by
  constructor
  · intro h
    have hK := h B.K (le_of_lt B.K_pos)
    have h2K := h (2 * B.K) (by linarith [B.K_pos])
    have h1 : B.αL + 1 = 2 * B.αR := (half_point_eq_iff B).mp hK
    have h2 : B.αL + 2 = 3 * B.αR := by
      rw [leftRate_at_twoK, rightRate_at_twoK] at h2K
      have hd1 : B.αL + 2 ≠ 0 := ne_of_gt (by linarith [B.αL_pos])
      have hd2 : 3 * B.αR ≠ 0 := ne_of_gt (by linarith [B.αR_pos])
      rw [div_eq_div_iff hd1 hd2] at h2K
      have h2V : 2 * B.V ≠ 0 := ne_of_gt (by linarith [B.V_pos])
      have := mul_left_cancel₀ h2V h2K
      linarith
    constructor <;> linarith
  · rintro ⟨hL, hR⟩ S hS
    unfold RateLawBridge.leftRate RateLawBridge.rightRate
      COMP.competitiveRate NCOMP.noncompetitiveRate
    rw [hL, hR]
    ring

/-- 两点判据（中文）：在 `S = K` 与 `S = 2K` 两处同时观察到两侧速率相等
当且仅当两个抑制因子都为 `1`。

Two-point criterion: simultaneous equality at `S = K` and `S = 2K` holds iff
both inhibition factors equal `1`. -/
theorem two_point_iff (B : RateLawBridge) :
    (B.leftRate B.K = B.rightRate B.K ∧
      B.leftRate (2 * B.K) = B.rightRate (2 * B.K)) ↔
        (B.αL = 1 ∧ B.αR = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : B.αL + 1 = 2 * B.αR := (half_point_eq_iff B).mp h1
    have h2' : B.αL + 2 = 3 * B.αR := by
      rw [leftRate_at_twoK, rightRate_at_twoK] at h2
      have hd1 : B.αL + 2 ≠ 0 := ne_of_gt (by linarith [B.αL_pos])
      have hd2 : 3 * B.αR ≠ 0 := ne_of_gt (by linarith [B.αR_pos])
      rw [div_eq_div_iff hd1 hd2] at h2
      have h2V : 2 * B.V ≠ 0 := ne_of_gt (by linarith [B.V_pos])
      have := mul_left_cancel₀ h2V h2
      linarith
    constructor <;> linarith
  · rintro ⟨hL, hR⟩
    unfold RateLawBridge.leftRate RateLawBridge.rightRate
      COMP.competitiveRate NCOMP.noncompetitiveRate
    rw [hL, hR]
    constructor <;> ring

/-- 单点不充分（中文）：存在一个正参数桥，在 `S = K` 处两侧速率相等，但
两侧速率函数不恒等。见证为 `(V,K,αL,αR) = (1,1,3,2)`：`S = K = 1` 处
两边都是 `1/4`，而 `αL ≠ 1`，故函数在别处不同。

One point is not sufficient: there is a positive bridge whose two rates agree
at `S = K` but whose rate functions are not identical.  Witness
`(V,K,αL,αR) = (1,1,3,2)`: at `S = K = 1` both equal `1/4`, while `αL ≠ 1`,
so the functions differ elsewhere. -/
theorem one_point_not_sufficient :
    ∃ B : RateLawBridge,
      B.leftRate B.K = B.rightRate B.K ∧
        ¬ (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) := by
  let B : RateLawBridge :=
    { V := 1, K := 1, αL := 3, αR := 2,
      V_pos := by norm_num, K_pos := by norm_num,
      αL_pos := by norm_num, αR_pos := by norm_num }
  refine ⟨B, ?_, ?_⟩
  · rw [half_point_eq_iff]
    norm_num [B]
  · intro h
    have h' := (agreement_iff B).mp h
    norm_num [B] at h'

/-! ## Apparent-parameter trade-off at matched factors -/

/-- 表观参数逐分量缩放（中文）：当两侧抑制因子相等（`αL = αR = α`）时，
竞争性表观参数对 `(V, αK)` 恰为非竞争性表观参数对 `(V/α, K)` 的 `α` 倍：
`V = α·(V/α)` 且 `αK = α·K`。这是两条卡片表观参数陈述之间的精确代数关系，
但两个速率函数仍不恒等（除非 `α = 1`）。

Componentwise apparent-parameter scaling: when the two inhibition factors
agree (`αL = αR = α`), the competitive apparent pair `(V, αK)` is exactly `α`
times the noncompetitive apparent pair `(V/α, K)`: `V = α·(V/α)` and
`αK = α·K`.  This is an exact algebraic relation between the two cards'
apparent-parameter statements, but the rate functions still differ unless
`α = 1`. -/
theorem apparent_parameters_scale (B : RateLawBridge) (hmatch : B.αL = B.αR) :
    COMP.apparentVmax B.V 1 = B.αR * NCOMP.apparentVmax B.V B.αR ∧
      COMP.apparentKm B.K B.αL 1 = B.αR * NCOMP.apparentKm B.K B.αR B.αR := by
  constructor
  · unfold COMP.apparentVmax NCOMP.apparentVmax
    field_simp [ne_of_gt B.αR_pos]
  · unfold COMP.apparentKm NCOMP.apparentKm
    rw [hmatch]
    field_simp [ne_of_gt B.αR_pos]

/-- 匹配因子下的判据（中文）：若 `αL = αR = α`，则两侧速率函数在 `S ≥ 0`
上恒等当且仅当 `α = 1`。

Matched-factor criterion: if `αL = αR = α`, the two rate functions agree on
`S ≥ 0` iff `α = 1`. -/
theorem matched_agreement_iff (B : RateLawBridge) (hmatch : B.αL = B.αR) :
    (∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S) ↔ B.αL = 1 := by
  rw [agreement_iff B]
  constructor
  · rintro ⟨hL, _⟩; exact hL
  · intro hL; exact ⟨hL, by rw [← hmatch]; exact hL⟩

/-- 正的可区分性陈述（中文）：只要两个抑制因子不同时为 `1`，就存在
`S ≥ 0` 使两侧速率不同——稳态速率观测可以区分两种理论。

Positive distinguishability statement: unless both inhibition factors equal
one, there is `S ≥ 0` where the two rates differ; steady-state rate
observations therefore distinguish the two theories. -/
theorem distinguishable_of_not_uninhibited (B : RateLawBridge)
    (h : ¬ (B.αL = 1 ∧ B.αR = 1)) :
    ∃ S : ℝ, 0 ≤ S ∧ B.leftRate S ≠ B.rightRate S := by
  by_contra hc
  have hc' : ∀ S : ℝ, 0 ≤ S → B.leftRate S = B.rightRate S := by
    intro S hS
    by_contra hne
    exact hc ⟨S, hS, hne⟩
  exact h ((agreement_iff B).mp hc')

end ChemRelation
