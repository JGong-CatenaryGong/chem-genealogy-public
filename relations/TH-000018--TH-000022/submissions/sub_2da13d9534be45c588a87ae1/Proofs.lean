/-
  ChemRelation — Proofs 关系证明模块
  ==================================

  All substantive lemmas used by the relation statement.  The left endpoint's
  declarations (namespace `MIX`) are used to *generate* the right endpoint's
  card-level clauses (namespace `UNCOMP`) on the candidate space
  `ChemRelation.Candidate`; the cross-theory identities are proved here by
  explicit field algebra over the two accepted interfaces.

  中文：本模块给出关系陈述所需的全部实质引理。左端声明（命名空间 `MIX`）用于在
  候选空间 `ChemRelation.Candidate` 上生成右端卡片级条款（命名空间 `UNCOMP`）；
  跨理论恒等式在此由双方接口上的显式域代数证明。

  No new chemistry is claimed. / 不主张新的化学内容。
-/
import Definitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

set_option linter.unusedVariables false

namespace ChemRelation

/-! ## 1. Bridge premise to rate-law identity / 桥前提推出速率律恒等式 -/

/-- 桥前提（中文）：若 `α_L = 1` 且 `β_L = α_R`，则左端混合抑制律等于右端反竞争律。
    English: Bridge premise: if `α_L = 1` and `β_L = α_R`, the left
    mixed-inhibition law equals the right uncompetitive law. -/
theorem bridge_rate_of_premise {V K S αL βL αR : ℝ}
    (h : bridgePremise αL βL αR) :
    MIX.rate V K S αL βL = UNCOMP.uncompetitiveRate V K S αR := by
  obtain ⟨h1, h2⟩ := h
  subst h1
  subst h2
  unfold MIX.rate UNCOMP.uncompetitiveRate
  simp

/-- 规范切片上的速率律恒等式（中文）：对任意 `V, K, S, ρ`，
    `MIX.rate V K S 1 ρ = UNCOMP.uncompetitiveRate V K S ρ`。
    English: Rate-law identity on the canonical slice: for all `V, K, S, ρ`,
    `MIX.rate V K S 1 ρ = UNCOMP.uncompetitiveRate V K S ρ`. -/
theorem bridge_rate (V K S ρ : ℝ) :
    MIX.rate V K S 1 ρ = UNCOMP.uncompetitiveRate V K S ρ :=
  bridge_rate_of_premise (bridgePremise_holds ρ)

/-- 左端自身的反竞争特例（中文）：`α_L = 1` 时混合抑制律等于左端反竞争律
    `MIX.uncompetitiveRate V K S ρ`（引用 `MIX.rate_eq_uncompetitive`）。
    English: The left card's own uncompetitive specialization: at `α_L = 1` the
    mixed law equals `MIX.uncompetitiveRate V K S ρ` (via
    `MIX.rate_eq_uncompetitive`). -/
theorem left_specialization (V K S ρ : ℝ) :
    MIX.rate V K S 1 ρ = MIX.uncompetitiveRate V K S ρ :=
  MIX.rate_eq_uncompetitive V K S 1 ρ rfl

/-- 右端自身的混合律特例（中文）：`UNCOMP.uncompetitiveRate V K S ρ` 等于
    `UNCOMP.mixedRate V K S 1 ρ`（引用 `UNCOMP.uncompetitiveRate_eq_mixedRate`）。
    English: The right card's own mixed-law specialization:
    `UNCOMP.uncompetitiveRate V K S ρ = UNCOMP.mixedRate V K S 1 ρ` (via
    `UNCOMP.uncompetitiveRate_eq_mixedRate`). -/
theorem right_specialization (V K S ρ : ℝ) :
    UNCOMP.uncompetitiveRate V K S ρ = UNCOMP.mixedRate V K S 1 ρ :=
  UNCOMP.uncompetitiveRate_eq_mixedRate V K S ρ

/-- 两个已特化的反竞争律是同一公式（中文）：`MIX.uncompetitiveRate V K S ρ` 与
    `UNCOMP.uncompetitiveRate V K S ρ` 定义展开后逐字相同。
    English: The two specialized uncompetitive laws are the same formula:
    `MIX.uncompetitiveRate V K S ρ` and `UNCOMP.uncompetitiveRate V K S ρ`
    unfold to the identical expression. -/
theorem specialized_rates_eq (V K S ρ : ℝ) :
    MIX.uncompetitiveRate V K S ρ = UNCOMP.uncompetitiveRate V K S ρ :=
  rfl

/-! ## 2. Shared-kernel RateLaw observation interface / 共享 kernel 观测接口 -/

/-- 共享 kernel `RateLaw` 接口上的观测一致性（中文）：左端在切片上的 `rateLaw`
    与右端反竞争 `rateLaw` 在每个 `S` 处给出相同速率。
    English: Observation agreement at the shared-kernel `RateLaw` interface: the
    left `rateLaw` on the slice and the right uncompetitive `rateLaw` return the
    same rate at every `S`. -/
theorem rateLaw_agree (V K ρ S : ℝ) :
    (MIX.rateLaw V K 1 ρ).rate S = (UNCOMP.uncompetitiveRateLaw V K ρ).rate S := by
  simp [MIX.rateLaw, UNCOMP.uncompetitiveRateLaw, MIX.rate, UNCOMP.uncompetitiveRate]

/-- 与右端混合 `RateLaw` 的观测一致性（中文）。
    English: Observation agreement with the right mixed `RateLaw`. -/
theorem rateLaw_mixed_agree (V K ρ S : ℝ) :
    (MIX.rateLaw V K 1 ρ).rate S = (UNCOMP.mixedRateLaw V K 1 ρ).rate S := by
  simp [MIX.rateLaw, UNCOMP.mixedRateLaw, MIX.rate, UNCOMP.mixedRate]

/-! ## 3. Apparent-parameter alignment / 表观参数对齐 -/

/-- 表观最大速率一致（中文）：`MIX.apparentVmax V ρ = UNCOMP.apparentVmax V ρ = V/ρ`。
    English: The apparent maximum velocities coincide:
    `MIX.apparentVmax V ρ = UNCOMP.apparentVmax V ρ = V/ρ`. -/
theorem apparentVmax_bridge (V ρ : ℝ) :
    MIX.apparentVmax V ρ = UNCOMP.apparentVmax V ρ :=
  rfl

/-- 表观 maximum velocity 的显式形式（中文）。
    English: Explicit form of the apparent maximum velocity. -/
theorem apparentVmax_form (V ρ : ℝ) : MIX.apparentVmax V ρ = V / ρ :=
  rfl

/-- 右端表观最大速率的显式形式（中文）。
    English: Explicit form of the right apparent maximum velocity. -/
theorem right_apparentVmax_form (V ρ : ℝ) : UNCOMP.apparentVmax V ρ = V / ρ :=
  rfl

/-- 表观 Michaelis 常数一致（中文）：`MIX.apparentKm K 1 ρ = UNCOMP.apparentKm K 1 ρ`。
    English: The apparent Michaelis constants coincide:
    `MIX.apparentKm K 1 ρ = UNCOMP.apparentKm K 1 ρ`. -/
theorem apparentKm_bridge (K ρ : ℝ) :
    MIX.apparentKm K 1 ρ = UNCOMP.apparentKm K 1 ρ :=
  rfl

/-- 左端表观 Michaelis 常数的切片形式（中文）：`MIX.apparentKm K 1 ρ = K/ρ`
    （这是 `MIX.uncompetitive_apparentKm` 在 `α = 1` 处的实例）。
    English: Slice form of the left apparent Michaelis constant:
    `MIX.apparentKm K 1 ρ = K/ρ` (the `α = 1` instance of
    `MIX.uncompetitive_apparentKm`). -/
theorem apparentKm_form (K ρ : ℝ) : MIX.apparentKm K 1 ρ = K / ρ :=
  MIX.uncompetitive_apparentKm (K := K) (α := 1) (β := ρ) rfl

/-- 右端表观 Michaelis 常数的显式形式（中文）：`UNCOMP.apparentKm K 1 ρ = K/ρ`。
    English: Explicit form of the right apparent Michaelis constant:
    `UNCOMP.apparentKm K 1 ρ = K/ρ` (via `UNCOMP.apparentKm_eq`). -/
theorem right_apparentKm_form (K ρ : ℝ) : UNCOMP.apparentKm K 1 ρ = K / ρ :=
  UNCOMP.apparentKm_eq K ρ

/-- 两个表观 Michaelis 常数都等于 `K/ρ`（中文）。
    English: Both apparent Michaelis constants equal `K/ρ`. -/
theorem apparentKm_both_form (K ρ : ℝ) :
    MIX.apparentKm K 1 ρ = K / ρ ∧ UNCOMP.apparentKm K 1 ρ = K / ρ :=
  ⟨apparentKm_form K ρ, right_apparentKm_form K ρ⟩

/-! ## 4. Transfer of the left card's results to the right card / 结果转移 -/

/-- 速率正性转移（中文）：候选空间上右端速率为正（引用 `MIX.rate_pos`）。
    English: Transfer of rate positivity: on the candidate space the right rate
    is positive (via `MIX.rate_pos`). -/
theorem transfer_pos {V K S ρ : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hρ : 0 < ρ) : 0 < UNCOMP.uncompetitiveRate V K S ρ := by
  have h := MIX.rate_pos V K S 1 ρ hV hK hS zero_lt_one hρ
  rwa [bridge_rate] at h

/-- 饱和上界转移（中文）：在候选空间上右端速率严格小于表观最大速率 `V/ρ`，
    由左端 `MIX.rate_lt_apparentVmax` 在 `α = 1`、`β = ρ` 处转移得到。
    English: Transfer of the saturation bound: on the candidate space the right
    rate is strictly below the apparent maximum velocity `V/ρ`, obtained from
    the left theorem `MIX.rate_lt_apparentVmax` at `α = 1`, `β = ρ`. -/
theorem transfer_bound {V K S ρ : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hρ : 0 < ρ) :
    UNCOMP.uncompetitiveRate V K S ρ < UNCOMP.apparentVmax V ρ := by
  have h := MIX.rate_lt_apparentVmax V K S 1 ρ hV hK hS zero_lt_one hρ
  rw [bridge_rate, apparentVmax_bridge] at h
  exact h

/-- 半饱和转移（中文）：在底物浓度等于 `K/ρ` 时，右端速率恰为 `(V/ρ)/2`，
    由左端 `MIX.half_max_at_apparentKm` 在切片上转移得到。
    English: Transfer of half-saturation: at substrate concentration `K/ρ` the
    right rate equals exactly `(V/ρ)/2`, obtained from the left theorem
    `MIX.half_max_at_apparentKm` on the slice. -/
theorem transfer_half {V K ρ : ℝ} (hV : 0 < V) (hK : 0 < K) (hρ : 0 < ρ) :
    UNCOMP.uncompetitiveRate V K (UNCOMP.apparentKm K 1 ρ) ρ =
      UNCOMP.apparentVmax V ρ / 2 := by
  have h := MIX.half_max_at_apparentKm V K 1 ρ hV hK zero_lt_one hρ
  rw [bridge_rate, apparentVmax_bridge] at h
  simpa [MIX.apparentKm, UNCOMP.apparentKm] using h

/-- 关于底物浓度的严格单调性转移（中文）：在候选空间上右端速率在 `S ≥ 0` 上
    严格递增。证明用左端 `MIX.rate_strictMono`（`S₁ > 0`）与左端 `MIX.rate_pos`
    （`S₁ = 0`）拼接。
    English: Transfer of strict monotonicity in the substrate concentration: on
    the candidate space the right rate is strictly increasing on `S ≥ 0`.  The
    proof composes the left theorem `MIX.rate_strictMono` (for `S₁ > 0`) with the
    left theorem `MIX.rate_pos` (for `S₁ = 0`). -/
theorem transfer_strictMonoOn {V K ρ : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hρ : 0 < ρ) :
    StrictMonoOn (fun S : ℝ => UNCOMP.uncompetitiveRate V K S ρ) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  rcases lt_or_eq_of_le ha' with ha0 | h0a
  · have hb0 : 0 < b := lt_trans ha0 hab
    have h := MIX.rate_strictMono V K a b 1 ρ hV hK zero_lt_one hρ ha0 hb0 hab
    rw [bridge_rate, bridge_rate] at h
    exact h
  · rw [← h0a]
    have hb0 : 0 < b := by linarith
    have hpos := MIX.rate_pos V K b 1 ρ hV hK hb0 zero_lt_one hρ
    rw [bridge_rate] at hpos
    simp [UNCOMP.uncompetitiveRate]
    exact hpos

/-! ## 5. Substrate asymptote / 底物渐近值 -/

/-- Michaelis–Menten 形式的底物渐近值（中文）：对任意 `V_m, K_m`，
    `V_m·S/(K_m + S) → V_m`（`S → ∞`）。该引理只由 `MIX.michaelisMentenRate`
    的定义证明，不使用右端工件的任何结果。
    English: Substrate asymptote of the Michaelis–Menten form: for arbitrary
    `V_m, K_m`, `V_m·S/(K_m + S) → V_m` as `S → ∞`.  Proved from the definition
    of `MIX.michaelisMentenRate` only; no result of the right artifact is used. -/
theorem michaelisMenten_tendsto (Vm Km : ℝ) :
    Filter.Tendsto (fun S : ℝ => MIX.michaelisMentenRate Vm Km S) Filter.atTop
      (nhds Vm) := by
  have hkey : ∀ S : ℝ, S ≠ 0 → Km + S ≠ 0 →
      MIX.michaelisMentenRate Vm Km S = Vm / (1 + Km * S⁻¹) := by
    intro S hS hKS
    have hEq : (1 : ℝ) + Km * S⁻¹ = (Km + S) * S⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hS]
      ring
    unfold MIX.michaelisMentenRate
    rw [hEq, div_eq_inv_mul, div_eq_inv_mul, mul_inv, inv_inv]
    ring
  have hinv : Filter.Tendsto (fun S : ℝ => S⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun S : ℝ => Km * S⁻¹) Filter.atTop (nhds (Km * 0)) :=
    Filter.Tendsto.const_mul Km hinv
  have h2 : Filter.Tendsto (fun S : ℝ => 1 + Km * S⁻¹) Filter.atTop (nhds (1 : ℝ)) := by
    simpa using (Filter.Tendsto.add (tendsto_const_nhds (x := (1 : ℝ))) h1)
  have h3 : Filter.Tendsto (fun S : ℝ => Vm / (1 + Km * S⁻¹)) Filter.atTop
      (nhds (Vm / 1)) :=
    Filter.Tendsto.div (tendsto_const_nhds (x := Vm)) h2 one_ne_zero
  rw [show (Vm / 1 : ℝ) = Vm from div_one Vm] at h3
  have hev : (fun S : ℝ => Vm / (1 + Km * S⁻¹)) =ᶠ[Filter.atTop]
      (fun S => MIX.michaelisMentenRate Vm Km S) := by
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ),
      Filter.eventually_gt_atTop (-Km)] with S hSne hSgt
    have hKSpos : 0 < Km + S := by linarith
    exact (hkey S hSne (ne_of_gt hKSpos)).symm
  exact Filter.Tendsto.congr' hev h3

/-- 底物渐近值转移（中文）：在候选空间上右端速率趋于 `V/ρ`。证明把
    `MIX.rate_eq_apparent` 给出的 Michaelis–Menten 形式代入
    `michaelisMenten_tendsto`。
    English: Transfer of the substrate asymptote: on the candidate space the
    right rate tends to `V/ρ`.  The proof substitutes the Michaelis–Menten form
    supplied by `MIX.rate_eq_apparent` into `michaelisMenten_tendsto`. -/
theorem transfer_tendsto {V K ρ : ℝ} (hV : 0 < V) (hK : 0 < K) (hρ : 0 < ρ) :
    Filter.Tendsto (fun S : ℝ => UNCOMP.uncompetitiveRate V K S ρ) Filter.atTop
      (nhds (UNCOMP.apparentVmax V ρ)) := by
  have hev : (fun S : ℝ => UNCOMP.uncompetitiveRate V K S ρ) =ᶠ[Filter.atTop]
      (fun S : ℝ =>
        MIX.michaelisMentenRate (UNCOMP.apparentVmax V ρ) (MIX.apparentKm K 1 ρ) S) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with S hS
    rw [← bridge_rate V K S ρ]
    have h := MIX.rate_eq_apparent V K S 1 ρ hV hK hS zero_lt_one hρ
    simpa [apparentVmax_bridge] using h
  have h := michaelisMenten_tendsto (UNCOMP.apparentVmax V ρ) (MIX.apparentKm K 1 ρ)
  exact Filter.Tendsto.congr' hev.symm h

/-! ## 4b. The right card's primary conclusion, re-derived from left theorems
       右端主声明结论的重新导出 -/

/-- Michaelis–Menten 形式在两端的定义逐字相同（中文）。
    English: The Michaelis–Menten forms of the two endpoints are the same formula. -/
theorem michaelisMenten_forms_eq (Vm Km S : ℝ) :
    MIX.michaelisMentenRate Vm Km S = UNCOMP.mmRate Vm Km S :=
  rfl

/-- 右端主声明的结论（中文）：在候选空间上，右端反竞争律的全部卡片级条款都由左端
    声明重新导出——速率律、混合律特化、显式公式、以 `(V/ρ, K/ρ)` 为表观参数的
    Michaelis–Menten 形式、两个表观参数值、严格上界与底物渐近值。该命题类型与已接受
    工件的主声明 `UNCOMP.uncompetitive_inhibition_law` 的结论逐项相同
    （见 `ChemRelation.right_primary_type_anchor`）。
    English: The right card's primary conclusion: on the candidate space every
    card-level clause of the right uncompetitive law is re-derived from left
    declarations — the rate law, its mixed-law specialization, the explicit
    formula, the Michaelis–Menten form with apparent parameters `(V/ρ, K/ρ)`, the
    two apparent-parameter values, the strict upper bound and the substrate
    asymptote.  The proposition type is term-by-term the conclusion of the
    accepted primary declaration `UNCOMP.uncompetitive_inhibition_law` (see
    `ChemRelation.right_primary_type_anchor`). -/
theorem right_card_primary {V K S ρ : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hρ : 0 < ρ) :
    UNCOMP.uncompetitiveRate V K S ρ = UNCOMP.mixedRate V K S 1 ρ ∧
      UNCOMP.uncompetitiveRate V K S ρ = V * S / (K + ρ * S) ∧
      UNCOMP.uncompetitiveRate V K S ρ =
        UNCOMP.mmRate (UNCOMP.apparentVmax V ρ) (UNCOMP.apparentKm K 1 ρ) S ∧
      UNCOMP.apparentVmax V ρ = V / ρ ∧
      UNCOMP.apparentKm K 1 ρ = K / ρ ∧
      UNCOMP.uncompetitiveRate V K S ρ < UNCOMP.apparentVmax V ρ ∧
      Filter.Tendsto (fun S' : ℝ => UNCOMP.uncompetitiveRate V K S' ρ) Filter.atTop
        (nhds (UNCOMP.apparentVmax V ρ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact right_specialization V K S ρ
  · rfl
  · rw [← bridge_rate V K S ρ, ← michaelisMenten_forms_eq]
    simpa [apparentVmax_bridge, apparentKm_bridge] using
      MIX.rate_eq_apparent V K S 1 ρ hV hK hS zero_lt_one hρ
  · exact right_apparentVmax_form V ρ
  · exact right_apparentKm_form K ρ
  · exact transfer_bound hV hK hS hρ
  · exact transfer_tendsto hV hK hρ

/-! ## 6. Mechanism-level correspondence (conditional) / 机制级对应（条件性） -/

/-- 机制级落点（中文）：右端快速平衡机制的速率在 `S ≥ 0` 上恰好是左端混合抑制律
    在切片 `(α_L, β_L) = (1, M.alpha)` 处的取值。条件于右端
    `UNCOMP.RapidEquilibrium` 的快速平衡结构假设（见 report 的 premise_gaps）。
    English: Mechanism-level landing: the right rapid-equilibrium mechanism rate
    on `S ≥ 0` is exactly the left mixed-inhibition law on the slice
    `(α_L, β_L) = (1, M.alpha)`.  Conditional on the rapid-equilibrium structural
    assumptions of `UNCOMP.RapidEquilibrium` (recorded in the report's
    premise_gaps). -/
theorem mechanism_lands (M : UNCOMP.RapidEquilibrium) {S : ℝ} (hS : 0 ≤ S) :
    M.rate S = MIX.rate M.Vmax M.Ks S 1 M.alpha := by
  have h := M.rate_eq_mixedRate S hS
  rw [h]
  unfold MIX.rate UNCOMP.mixedRate
  simp [one_mul]

/-- 机制见证（中文）：给定 `0 < V`、`0 < K`、`1 ≤ ρ`，可构造一个右端快速平衡机制，
    其 `K_s = K`、`K_i = 1`、`V_max = V`、`α = ρ`，因而其速率在 `S ≥ 0` 上等于
    右端反竞争律（也等于左端切片律）。这是机制级反向可实现性，条件是物理抑制区
    `ρ ≥ 1`（`I = ρ − 1 ≥ 0`）。
    English: Mechanism witness: given `0 < V`, `0 < K` and `1 ≤ ρ`, one can build
    a right rapid-equilibrium mechanism with `K_s = K`, `K_i = 1`, `V_max = V` and
    `α = ρ`, whose rate on `S ≥ 0` equals the right uncompetitive law (and hence
    the left slice law).  This is mechanism-level reverse realizability,
    conditional on the physical inhibition regime `ρ ≥ 1` (`I = ρ − 1 ≥ 0`). -/
noncomputable def realizedMechanism (V K ρ : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hρ : 1 ≤ ρ) : UNCOMP.RapidEquilibrium where
  substrateBinding :=
    { kForward := K, kReverse := 1, kForward_pos := hK, kReverse_pos := one_pos }
  inhibitorBinding :=
    { kForward := 1, kReverse := 1, kForward_pos := one_pos, kReverse_pos := one_pos }
  Vmax := V
  Vmax_pos := hV
  I := ρ - 1
  I_nonneg := by linarith

/-- 构造机制的底物常数（中文）：`K_s = K`。
    English: Substrate constant of the constructed mechanism: `K_s = K`. -/
theorem realizedMechanism_Ks (V K ρ : ℝ) (hV : 0 < V) (hK : 0 < K) (hρ : 1 ≤ ρ) :
    (realizedMechanism V K ρ hV hK hρ).Ks = K := by
  unfold UNCOMP.RapidEquilibrium.Ks realizedMechanism
  simp [ChemLean.Kernel.PreEquilibriumApprox.K_eq]

/-- 构造机制的抑制剂常数（中文）：`K_i = 1`。
    English: Inhibitor constant of the constructed mechanism: `K_i = 1`. -/
theorem realizedMechanism_Ki (V K ρ : ℝ) (hV : 0 < V) (hK : 0 < K) (hρ : 1 ≤ ρ) :
    (realizedMechanism V K ρ hV hK hρ).Ki = 1 := by
  unfold UNCOMP.RapidEquilibrium.Ki realizedMechanism
  simp [ChemLean.Kernel.PreEquilibriumApprox.K_eq]

/-- 构造机制的反竞争因子（中文）：`α = 1 + (ρ − 1)/1 = ρ`。
    English: Uncompetitive factor of the constructed mechanism: `α = 1 + (ρ − 1)/1 = ρ`. -/
theorem realizedMechanism_alpha (V K ρ : ℝ) (hV : 0 < V) (hK : 0 < K) (hρ : 1 ≤ ρ) :
    (realizedMechanism V K ρ hV hK hρ).alpha = ρ := by
  unfold UNCOMP.RapidEquilibrium.alpha
  rw [realizedMechanism_Ki]
  simp [realizedMechanism]

/-- 构造机制的速率实现（中文）：`M.rate S = UNCOMP.uncompetitiveRate V K S ρ`。
    English: Rate realization of the constructed mechanism:
    `M.rate S = UNCOMP.uncompetitiveRate V K S ρ`. -/
theorem law_realization (V K ρ : ℝ) (hV : 0 < V) (hK : 0 < K) (hρ : 1 ≤ ρ)
    {S : ℝ} (hS : 0 ≤ S) :
    (realizedMechanism V K ρ hV hK hρ).rate S =
      UNCOMP.uncompetitiveRate V K S ρ := by
  have h := (realizedMechanism V K ρ hV hK hρ).rate_eq_uncompetitiveRate S hS
  rw [h]
  rw [realizedMechanism_Ks, realizedMechanism_alpha]
  simp [realizedMechanism]

/-! ## 7. Sharpness of the mapping / 映射的尖锐性 -/

/-- 映射边界的充要条件（中文）：设 `V, K, α_L, β_L, α_R` 全为正，则左端混合抑制律
    与右端反竞争律在一切 `S > 0` 上相等，当且仅当 `α_L = 1` 且 `β_L = α_R`。
    因此候选空间恰是使左端律成为某个反竞争律的最大参数集；`α_L ≠ 1` 或
    `β_L ≠ α_R` 的左端参数落在候选空间之外，二者可区分。
    English: Exact boundary of the mapping: for positive `V, K, α_L, β_L, α_R`,
    the left mixed law and the right uncompetitive law agree at every `S > 0`
    iff `α_L = 1` and `β_L = α_R`.  Hence the candidate space is exactly the
    maximal set of left parameters whose law is an uncompetitive law; left
    parameters with `α_L ≠ 1` or `β_L ≠ α_R` lie outside it and the two
    formalizations are distinguishable there. -/
theorem boundary_iff {V K αL βL αR : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hαL : 0 < αL) (hβL : 0 < βL) (hαR : 0 < αR) :
    ((∀ S : ℝ, 0 < S →
        MIX.rate V K S αL βL = UNCOMP.uncompetitiveRate V K S αR) ↔
      (αL = 1 ∧ βL = αR)) := by
  constructor
  · intro h
    have hden : ∀ S : ℝ, 0 < S → αL * K + βL * S = K + αR * S := by
      intro S hS
      have h1 : 0 < αL * K + βL * S := add_pos (mul_pos hαL hK) (mul_pos hβL hS)
      have h2 : 0 < K + αR * S := add_pos hK (mul_pos hαR hS)
      have hnum : V * S ≠ 0 := ne_of_gt (mul_pos hV hS)
      have hr := h S hS
      unfold MIX.rate UNCOMP.uncompetitiveRate at hr
      have hmul : (V * S) * (K + αR * S) = (V * S) * (αL * K + βL * S) :=
        (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp hr
      exact (mul_left_cancel₀ hnum hmul).symm
    have h1 := hden 1 (by norm_num)
    have h2 := hden 2 (by norm_num)
    constructor
    · have hA : αL * K = K := by linarith
      have hK1 : αL * K = 1 * K := by simpa using hA
      exact mul_right_cancel₀ (ne_of_gt hK) hK1
    · linarith
  · rintro ⟨rfl, rfl⟩ S hS
    unfold MIX.rate UNCOMP.uncompetitiveRate
    simp

end ChemRelation
