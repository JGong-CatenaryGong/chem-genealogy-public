/-
  ChemRelation — Statements 主声明、边界与见证
  ============================================

  Main result / 主结果:
  `ChemRelation.Result` bundles the machine-checked implication from the left
  card TH-000018 (Mixed Inhibition, namespace `MIX`) to the right card
  TH-000022 (Uncompetitive Inhibition, namespace `UNCOMP`) on the candidate
  space `ChemRelation.Candidate`: left parameters `(V,K,S,α_L,β_L) =
  (V,K,S,1,ρ)` and right parameters `(V,K,S,α_R) = (V,K,S,ρ)` with all
  quantities positive.

  中文：`ChemRelation.Result` 汇总从 TH-000018（混合抑制，命名空间 `MIX`）到
  TH-000022（反竞争性抑制，命名空间 `UNCOMP`）的机器可检验蕴含：候选空间为
  `ChemRelation.Candidate`，左参数 `(V,K,S,α_L,β_L) = (V,K,S,1,ρ)`，右参数
  `(V,K,S,α_R) = (V,K,S,ρ)`，全部为正。

  The structure records (i) the bridge-premise rate-law identity, (ii) the two
  cards' own specializations, (iii) apparent-parameter alignment, (iv) transfer
  of positivity, saturation bound, half-saturation, monotonicity and substrate
  asymptote from left theorems, (v) shared-kernel `RateLaw` observation
  agreement, (vi) the conditional mechanism-level landing and realization, and
  (vii) the sharp mapping boundary together with nonempty concrete witnesses.

  结构记录：(i) 桥前提给出的速率律恒等式；(ii) 两张卡片各自的特化；(iii) 表观
  参数对齐；(iv) 由左端定理转移的正性、饱和上界、半饱和、单调性与底物渐近值；
  (v) 共享 kernel `RateLaw` 观测一致性；(vi) 条件性的机制级落点与实现；
  (vii) 尖锐的映射边界与非空具体见证。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used. / 不使用任何禁止的证明构造。
-/
import Proofs

set_option linter.unusedVariables false

namespace ChemRelation

/-- 关系主陈述（中文）：在候选空间上，左端混合抑制理论经桥前提
    `α_L = 1`、`β_L = α_R` 蕴含右端反竞争抑制理论的全部卡片级代数条款，并给出
    表观参数对齐、机制级条件对应与映射尖锐性。英文见各字段注释。
    Primary relation statement: on the candidate space, the left mixed-inhibition
    theory, through the bridge premise `α_L = 1`, `β_L = α_R`, implies all
    card-level algebraic clauses of the right uncompetitive theory, together with
    apparent-parameter alignment, conditional mechanism-level correspondence and
    the sharpness of the mapping. -/
structure ResultStatement : Prop where
  /-- 桥前提 ⇒ 速率律恒等式（中文）。
  Bridge premise ⇒ rate-law identity. -/
  bridge_rate_law : ∀ {V K S αL βL αR : ℝ}, bridgePremise αL βL αR →
      MIX.rate V K S αL βL = UNCOMP.uncompetitiveRate V K S αR
  /-- 规范切片上的左右速率律恒等式（中文）。
  Left-right rate-law identity on the canonical slice. -/
  slice_rate : ∀ (V K S ρ : ℝ),
      MIX.rate V K S 1 ρ = UNCOMP.uncompetitiveRate V K S ρ
  /-- 左端自身的反竞争特化（中文）。
  The left card's own uncompetitive specialization. -/
  left_specialization : ∀ (V K S ρ : ℝ),
      MIX.rate V K S 1 ρ = MIX.uncompetitiveRate V K S ρ
  /-- 两个已特化的反竞争律是同一公式（中文）。
  The two specialized uncompetitive laws are the same formula. -/
  specialized_rates : ∀ (V K S ρ : ℝ),
      MIX.uncompetitiveRate V K S ρ = UNCOMP.uncompetitiveRate V K S ρ
  /-- 右端自身的混合律特化（中文）。
  The right card's own mixed-law specialization. -/
  right_specialization : ∀ (V K S ρ : ℝ),
      UNCOMP.uncompetitiveRate V K S ρ = UNCOMP.mixedRate V K S 1 ρ
  /-- 共享 kernel `RateLaw` 观测一致性（中文）。
  Observation agreement at the shared-kernel `RateLaw` interface. -/
  rateLaw_agreement : ∀ (V K ρ S : ℝ),
      (MIX.rateLaw V K 1 ρ).rate S = (UNCOMP.uncompetitiveRateLaw V K ρ).rate S
  /-- 与右端混合 `RateLaw` 的观测一致性（中文）。
  Observation agreement with the right mixed `RateLaw`. -/
  rateLaw_mixed_agreement : ∀ (V K ρ S : ℝ),
      (MIX.rateLaw V K 1 ρ).rate S = (UNCOMP.mixedRateLaw V K 1 ρ).rate S
  /-- 表观最大速率对齐（中文）。
  Apparent maximum velocities coincide. -/
  apparentVmax_agreement : ∀ (V ρ : ℝ),
      MIX.apparentVmax V ρ = UNCOMP.apparentVmax V ρ
  /-- 两侧表观最大速率都等于 `V/ρ`（中文）。
  Both apparent maximum velocities equal `V/ρ`. -/
  apparentVmax_value : ∀ (V ρ : ℝ),
      MIX.apparentVmax V ρ = V / ρ ∧ UNCOMP.apparentVmax V ρ = V / ρ
  /-- 表观 Michaelis 常数对齐（中文）。
  Apparent Michaelis constants coincide. -/
  apparentKm_agreement : ∀ (K ρ : ℝ),
      MIX.apparentKm K 1 ρ = UNCOMP.apparentKm K 1 ρ
  /-- 两侧表观 Michaelis 常数都等于 `K/ρ`（中文）。
  Both apparent Michaelis constants equal `K/ρ`. -/
  apparentKm_value : ∀ (K ρ : ℝ),
      MIX.apparentKm K 1 ρ = K / ρ ∧ UNCOMP.apparentKm K 1 ρ = K / ρ
  /-- 速率正性转移（中文）。
  Transfer of rate positivity. -/
  positivity_transfer : ∀ {V K S ρ : ℝ}, Candidate V K S ρ →
      0 < UNCOMP.uncompetitiveRate V K S ρ
  /-- 饱和上界转移（中文）。
  Transfer of the saturation bound. -/
  bound_transfer : ∀ {V K S ρ : ℝ}, Candidate V K S ρ →
      UNCOMP.uncompetitiveRate V K S ρ < UNCOMP.apparentVmax V ρ
  /-- 半饱和转移（中文）。
  Transfer of half-saturation. -/
  half_saturation_transfer : ∀ {V K ρ : ℝ}, 0 < V → 0 < K → 0 < ρ →
      UNCOMP.uncompetitiveRate V K (UNCOMP.apparentKm K 1 ρ) ρ =
        UNCOMP.apparentVmax V ρ / 2
  /-- 关于底物浓度的严格单调性转移（中文）。
  Transfer of strict monotonicity in the substrate concentration. -/
  monotonicity_transfer : ∀ {V K ρ : ℝ}, 0 < V → 0 < K → 0 < ρ →
      StrictMonoOn (fun S : ℝ => UNCOMP.uncompetitiveRate V K S ρ) (Set.Ici 0)
  /-- 底物渐近值转移（中文）。
  Transfer of the substrate asymptote. -/
  asymptote_transfer : ∀ {V K ρ : ℝ}, 0 < V → 0 < K → 0 < ρ →
      Filter.Tendsto (fun S : ℝ => UNCOMP.uncompetitiveRate V K S ρ) Filter.atTop
        (nhds (UNCOMP.apparentVmax V ρ))
  /-- 机制级落点（中文），条件于右端快速平衡结构假设。
  Mechanism-level landing, conditional on the right rapid-equilibrium structure. -/
  mechanism_landing : ∀ (M : UNCOMP.RapidEquilibrium) {S : ℝ}, 0 ≤ S →
      M.rate S = MIX.rate M.Vmax M.Ks S 1 M.alpha
  /-- 机制级实现（中文），条件于物理抑制区 `ρ ≥ 1`。
  Mechanism-level realization, conditional on the physical regime `ρ ≥ 1`. -/
  mechanism_realization : ∀ {V K ρ : ℝ} (hV : 0 < V) (hK : 0 < K) (hρ : 1 ≤ ρ)
      {S : ℝ}, 0 ≤ S →
      (realizedMechanism V K ρ hV hK hρ).rate S = UNCOMP.uncompetitiveRate V K S ρ
  /-- 映射边界的充要条件（中文）。
  Exact boundary of the mapping. -/
  mapping_boundary : ∀ {V K αL βL αR : ℝ}, 0 < V → 0 < K → 0 < αL → 0 < βL →
      0 < αR →
      ((∀ S : ℝ, 0 < S →
          MIX.rate V K S αL βL = UNCOMP.uncompetitiveRate V K S αR) ↔
        (αL = 1 ∧ βL = αR))
  /-- 右端主声明结论的重新导出（中文）：该七项合取与已接受主声明
      `UNCOMP.uncompetitive_inhibition_law` 的结论逐项相同，但这里由左端 `MIX` 声明
      生成（`ChemRelation.right_card_primary`）。
      Re-derivation of the right primary conclusion: this seven-part conjunction is
      term-by-term the conclusion of the accepted primary declaration
      `UNCOMP.uncompetitive_inhibition_law`, but is generated here from left `MIX`
      declarations (`ChemRelation.right_card_primary`). -/
  right_card_primary : ∀ {V K S ρ : ℝ}, 0 < V → 0 < K → 0 < S → 0 < ρ →
      UNCOMP.uncompetitiveRate V K S ρ = UNCOMP.mixedRate V K S 1 ρ ∧
      UNCOMP.uncompetitiveRate V K S ρ = V * S / (K + ρ * S) ∧
      UNCOMP.uncompetitiveRate V K S ρ =
        UNCOMP.mmRate (UNCOMP.apparentVmax V ρ) (UNCOMP.apparentKm K 1 ρ) S ∧
      UNCOMP.apparentVmax V ρ = V / ρ ∧
      UNCOMP.apparentKm K 1 ρ = K / ρ ∧
      UNCOMP.uncompetitiveRate V K S ρ < UNCOMP.apparentVmax V ρ ∧
      Filter.Tendsto (fun S' : ℝ => UNCOMP.uncompetitiveRate V K S' ρ) Filter.atTop
        (nhds (UNCOMP.apparentVmax V ρ))
  /-- 候选空间非空的具体见证（中文）。
  A concrete nonempty witness of the candidate space. -/
  witness_nonempty : ∃ V K S ρ : ℝ, Candidate V K S ρ
  /-- 具体速率见证（中文）：`(V,K,S,ρ) = (12,2,6,4)` 时左右速率同为 `36/13`。
  Concrete rate witness: at `(V,K,S,ρ) = (12,2,6,4)` both rates are `36/13`. -/
  witness_rate : MIX.rate 12 2 6 1 4 = 36 / 13 ∧
      UNCOMP.uncompetitiveRate 12 2 6 4 = 36 / 13
  /-- 具体表观参数见证（中文）。
  Concrete apparent-parameter witness. -/
  witness_values : UNCOMP.apparentVmax 12 4 = 3 ∧
      UNCOMP.apparentKm 2 1 4 = 1 / 2
  /-- 具体饱和上界见证（中文）：`36/13 < 3`。
  Concrete saturation-bound witness: `36/13 < 3`. -/
  witness_bound : UNCOMP.uncompetitiveRate 12 2 6 4 < UNCOMP.apparentVmax 12 4
  /-- 具体半饱和见证（中文）：在 `S = K/ρ = 1/2` 处速率为 `3/2`。
  Concrete half-saturation witness: at `S = K/ρ = 1/2` the rate is `3/2`. -/
  witness_half : UNCOMP.uncompetitiveRate 12 2 (UNCOMP.apparentKm 2 1 4) 4 =
      UNCOMP.apparentVmax 12 4 / 2
  /-- 具体排除点见证（中文）：左端竞争切片与右端律在 `(12,2,6)` 处不同。
  Concrete exclusion-point witness: the left competitive slice and the right law
  differ at `(12,2,6)`. -/
  witness_exclusion : MIX.rate 12 2 6 2 1 = 36 / 5 ∧
      UNCOMP.uncompetitiveRate 12 2 6 4 = 36 / 13 ∧
      (36 : ℝ) / 5 ≠ 36 / 13

/-- 主结果（中文）：`ChemRelation.Result : ChemRelation.ResultStatement`。
    English: The primary relation result. -/
theorem Result : ResultStatement where
  bridge_rate_law := fun h => bridge_rate_of_premise h
  slice_rate := fun V K S ρ => bridge_rate V K S ρ
  left_specialization := fun V K S ρ => left_specialization V K S ρ
  specialized_rates := fun V K S ρ => specialized_rates_eq V K S ρ
  right_specialization := fun V K S ρ => right_specialization V K S ρ
  rateLaw_agreement := fun V K ρ S => rateLaw_agree V K ρ S
  rateLaw_mixed_agreement := fun V K ρ S => rateLaw_mixed_agree V K ρ S
  apparentVmax_agreement := fun V ρ => apparentVmax_bridge V ρ
  apparentVmax_value := fun V ρ => ⟨apparentVmax_form V ρ, right_apparentVmax_form V ρ⟩
  apparentKm_agreement := fun K ρ => apparentKm_bridge K ρ
  apparentKm_value := fun K ρ => apparentKm_both_form K ρ
  positivity_transfer := by
    intro V K S ρ h
    exact transfer_pos h.1 h.2.1 h.2.2.1 h.2.2.2
  bound_transfer := by
    intro V K S ρ h
    exact transfer_bound h.1 h.2.1 h.2.2.1 h.2.2.2
  half_saturation_transfer := fun hV hK hρ => transfer_half hV hK hρ
  monotonicity_transfer := fun hV hK hρ => transfer_strictMonoOn hV hK hρ
  asymptote_transfer := fun hV hK hρ => transfer_tendsto hV hK hρ
  mechanism_landing := fun M S hS => mechanism_lands M hS
  mechanism_realization := fun hV hK hρ S hS => law_realization _ _ _ hV hK hρ hS
  mapping_boundary := fun hV hK hαL hβL hαR =>
    boundary_iff hV hK hαL hβL hαR
  right_card_primary := fun hV hK hS hρ => right_card_primary hV hK hS hρ
  witness_nonempty := ⟨12, 2, 6, 4, by norm_num [Candidate]⟩
  witness_rate := by
    constructor <;> norm_num [MIX.rate, UNCOMP.uncompetitiveRate]
  witness_values := by
    constructor <;> norm_num [UNCOMP.apparentVmax, UNCOMP.apparentKm]
  witness_bound := by
    norm_num [UNCOMP.uncompetitiveRate, UNCOMP.apparentVmax]
  witness_half := by
    norm_num [UNCOMP.uncompetitiveRate, UNCOMP.apparentVmax, UNCOMP.apparentKm]
  witness_exclusion := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [MIX.rate, UNCOMP.uncompetitiveRate]

/-- 类型锚点（中文）：`ChemRelation.right_card_primary` 所陈述的七项合取正是已接受
    主声明 `UNCOMP.uncompetitive_inhibition_law` 的结论——本定理直接以该主声明填充该
    类型，从而在类型层面核准“左端生成右端主声明结论”的确切含义。
    English: Type anchor: the seven-part conjunction stated by
    `ChemRelation.right_card_primary` is exactly the conclusion of the accepted
    primary declaration `UNCOMP.uncompetitive_inhibition_law`; this theorem fills
    that type directly with the accepted primary declaration, certifying at the
    type level what 'the left generates the right primary conclusion' means. -/
theorem right_primary_type_anchor {V K S ρ : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hS : 0 < S) (hρ : 0 < ρ) :
      UNCOMP.uncompetitiveRate V K S ρ = UNCOMP.mixedRate V K S 1 ρ ∧
      UNCOMP.uncompetitiveRate V K S ρ = V * S / (K + ρ * S) ∧
      UNCOMP.uncompetitiveRate V K S ρ =
        UNCOMP.mmRate (UNCOMP.apparentVmax V ρ) (UNCOMP.apparentKm K 1 ρ) S ∧
      UNCOMP.apparentVmax V ρ = V / ρ ∧
      UNCOMP.apparentKm K 1 ρ = K / ρ ∧
      UNCOMP.uncompetitiveRate V K S ρ < UNCOMP.apparentVmax V ρ ∧
      Filter.Tendsto (fun S' : ℝ => UNCOMP.uncompetitiveRate V K S' ρ) Filter.atTop
        (nhds (UNCOMP.apparentVmax V ρ)) :=
  UNCOMP.uncompetitive_inhibition_law hV hK hS hρ

/-! ## Compatibility boundary and exclusion point / 相容性边界与排除点 -/

/-- 候选空间刻画（中文）：正参数下，左端混合抑制律与右端反竞争律在一切 `S > 0`
    上相等，当且仅当桥前提 `bridgePremise α_L β_L α_R` 成立。因此候选空间不是
    任意选择，而是使左端律成为某个反竞争律的最大参数集。
    English: Characterization of the candidate space: for positive parameters the
    left mixed law and the right uncompetitive law agree at every `S > 0` iff the
    bridge premise `bridgePremise α_L β_L α_R` holds.  The candidate space is
    therefore not an arbitrary choice: it is the maximal set of left parameters
    whose law is an uncompetitive law. -/
theorem candidate_space_characterization {V K αL βL αR : ℝ} (hV : 0 < V)
    (hK : 0 < K) (hαL : 0 < αL) (hβL : 0 < βL) (hαR : 0 < αR) :
    ((∀ S : ℝ, 0 < S →
        MIX.rate V K S αL βL = UNCOMP.uncompetitiveRate V K S αR) ↔
      bridgePremise αL βL αR) :=
  boundary_iff hV hK hαL hβL hαR

/-- 排除点（中文）：在 `(V,K,S) = (12,2,6)` 处，左端竞争性切片
    `(α_L,β_L) = (2,1)` 给出速率 `36/5`，而右端反竞争律取 `α_R = 4` 给出 `36/13`；
    两者不同，故该左端参数落在候选空间之外。
    English: Exclusion point: at `(V,K,S) = (12,2,6)` the left competitive slice
    `(α_L,β_L) = (2,1)` gives rate `36/5`, while the right uncompetitive law with
    `α_R = 4` gives `36/13`; the two differ, so this left parameter lies outside
    the candidate space. -/
theorem exclusion_point :
    MIX.rate 12 2 6 2 1 = 36 / 5 ∧
      UNCOMP.uncompetitiveRate 12 2 6 4 = 36 / 13 ∧
      (36 : ℝ) / 5 ≠ 36 / 13 :=
  ⟨by norm_num [MIX.rate], by norm_num [UNCOMP.uncompetitiveRate], by norm_num⟩

/-- 无反向蕴含（中文）：存在正的左端参数（竞争性切片 `(2,1)`），使得没有任何正
    `α_R` 让左端律在一切 `S > 0` 上与右端律相等。因此右端反竞争理论不蕴含一般
    混合抑制理论；本关系是单向蕴含，而不是等价。
    English: No converse implication: there are positive left parameters (the
    competitive slice `(2,1)`) for which no positive `α_R` makes the left law
    equal the right law at every `S > 0`.  Hence the right uncompetitive theory
    does not imply the general mixed-inhibition theory: the relation is a
    one-directional implication, not an equivalence. -/
theorem no_converse :
    ¬ ∃ αR : ℝ, 0 < αR ∧ ∀ S : ℝ, 0 < S →
      MIX.rate 12 2 S 2 1 = UNCOMP.uncompetitiveRate 12 2 S αR := by
  rintro ⟨αR, hαR, h⟩
  have hb := (boundary_iff (V := 12) (K := 2) (αL := 2) (βL := 1) (αR := αR)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hαR).mp h
  exact absurd hb.1 (by norm_num)

/-- 非空具体见证（中文）：在 `(V,K,S,ρ) = (12,2,6,4)` 处，左右速率同为 `36/13`，
    表观参数为 `3` 与 `1/2`，半饱和点 `S = K/ρ = 1/2` 处速率为 `3/2`，且
    `36/13 < 3`；该点属于候选空间。
    English: Nonempty concrete witness: at `(V,K,S,ρ) = (12,2,6,4)` both rates are
    `36/13`, the apparent parameters are `3` and `1/2`, the rate at the
    half-saturation point `S = K/ρ = 1/2` is `3/2`, and `36/13 < 3`; the point
    belongs to the candidate space. -/
theorem witness :
    Candidate 12 2 6 4 ∧
      MIX.rate 12 2 6 1 4 = 36 / 13 ∧
      UNCOMP.uncompetitiveRate 12 2 6 4 = 36 / 13 ∧
      UNCOMP.apparentVmax 12 4 = 3 ∧
      UNCOMP.apparentKm 2 1 4 = 1 / 2 ∧
      UNCOMP.uncompetitiveRate 12 2 (UNCOMP.apparentKm 2 1 4) 4 =
        UNCOMP.apparentVmax 12 4 / 2 ∧
      UNCOMP.uncompetitiveRate 12 2 6 4 < UNCOMP.apparentVmax 12 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Candidate, MIX.rate, UNCOMP.uncompetitiveRate, UNCOMP.apparentVmax,
      UNCOMP.apparentKm]

/-- 机制级具体见证（中文）：右端接口自带的具体快速平衡机制
    `UNCOMP.Examples.exampleMechanism`（`V_max = 12`、`K_s = 2`、`K_i = 4`、
    `I = 12`，故 `α = 4`）在 `S = 6` 处的速率恰好是左端混合律在切片
    `(α_L,β_L) = (1,4)` 处的取值。
    English: Mechanism-level concrete witness: the right interface's own concrete
    rapid-equilibrium mechanism `UNCOMP.Examples.exampleMechanism`
    (`V_max = 12`, `K_s = 2`, `K_i = 4`, `I = 12`, hence `α = 4`) has at `S = 6`
    exactly the value of the left mixed law on the slice `(α_L,β_L) = (1,4)`. -/
theorem witness_mechanism :
    UNCOMP.Examples.exampleMechanism.rate 6 =
      MIX.rate UNCOMP.Examples.exampleMechanism.Vmax
        UNCOMP.Examples.exampleMechanism.Ks 6 1
        UNCOMP.Examples.exampleMechanism.alpha :=
  mechanism_lands UNCOMP.Examples.exampleMechanism (by norm_num : (0 : ℝ) ≤ 6)

end ChemRelation
