/-
  ChemRelation — main comparison statements between

  * TH-000015 "Competitive Inhibition" (namespace `COMP`), card law
    `v_C(S) = V·S/(α·K + S)`, and
  * TH-000020 "Quasi-Steady-State Approximation" (namespace `QSSA`), card law
    `v_Q(S) = V_max·S/(K_m + S)`,

  on the shared steady-state rate observable `v(S)` and under the explicit
  matched-parameter bridge `ChemRelation.MatchedBridge` (shared `V`, shared `K`,
  `V = M.Vmax`, `K = M.Km`, positive dimensionless competitive factor `α`).

  Main content:

  * `zero_inhibitor_agreement` — on the zero-inhibitor slice `α = 1` the two
    rate functions coincide identically (on all of `ℝ`, hence on `S ≥ 0`);
  * `agreement_iff` — at **any single** positive substrate concentration,
    equality of the two rate readings holds **iff** `α = 1`; unlike a
    two-slice comparison, one positive reading already decides the question;
  * `strict_separation` — in the strict-inhibition regime `1 < α` the
    competitive rate is strictly below the QSSA rate at every `S > 0`, the gap
    being the apparent Michaelis-constant shift `K ↦ α·K`;
  * `leftRate_eq_decoded_qssa_form` / `rightRate_eq_shared` — the two cards are
    the same two-parameter Michaelis–Menten family under the apparent-parameter
    decode `K_m ↦ α·K`, `V_max ↦ V`; this is a parameter-space statement and is
    **not** used as a same-parameter equivalence certificate.
-/
import Proofs

namespace ChemRelation

/-! ## Zero-inhibitor slice: exact agreement -/

/-- **主结果 (1)：零抑制剂切片上的精确一致**（中文）。当左端竞争性抑制因子取
`α = 1`（即 `I = 0`）时，在桥参数下左端速率与 QSSA 速率在**所有**实数 `S` 上相等；
特别地在物理域 `S ≥ 0` 上恒等。

**(1) Exact agreement on the zero-inhibitor slice.** When the competitive
inhibition factor is `α = 1` (i.e. `I = 0`), the two rate readings agree for
**every** real `S`, hence identically on the physical domain `S ≥ 0`. -/
theorem zero_inhibitor_agreement (B : MatchedBridge) (hα : B.alpha = 1) (S : ℝ) :
    B.leftRate S = B.rightRate S := by
  rw [B.leftRate_of_alpha_eq_one S hα, B.rightRate_eq_shared S]

/-! ## Single-point criterion -/

/-- **主结果 (2)：单点判据**（中文）。在桥参数下，只要在一个正的底物浓度
`S > 0` 处两侧速率读数相等，就**当且仅当** `α = 1`。因此速率接口上的“不可区分”
与“零抑制剂”完全等价：任一单个正底物读数即可判定。

**(2) Single-point criterion.** At the bridge parameters, equality of the two
rate readings at one positive substrate concentration `S > 0` holds **iff**
`α = 1`.  Observational indistinguishability at the rate interface is therefore
exactly the zero-inhibitor condition, and a single positive reading decides it. -/
theorem agreement_iff (B : MatchedBridge) {S : ℝ} (hS : 0 < S) :
    B.leftRate S = B.rightRate S ↔ B.alpha = 1 := by
  constructor
  · intro h
    have h' : B.leftRate S = B.sharedMmRate S := by
      rw [h, B.rightRate_eq_shared S]
    unfold MatchedBridge.leftRate MatchedBridge.sharedMmRate COMP.competitiveRate
      COMP.mmRate at h'
    have hVS : 0 < B.V * S := mul_pos B.V_pos hS
    have hd₁ : B.alpha * B.K + S ≠ 0 :=
      ne_of_gt (add_pos (mul_pos B.alpha_pos B.K_pos) hS)
    have hd₂ : B.K + S ≠ 0 := ne_of_gt (add_pos B.K_pos hS)
    have hcross : B.V * S * (B.K + S) = B.V * S * (B.alpha * B.K + S) :=
      (div_eq_div_iff hd₁ hd₂).mp h'
    have hsum : B.K + S = B.alpha * B.K + S :=
      mul_left_cancel₀ (ne_of_gt hVS) hcross
    have hK : B.K = B.alpha * B.K := by linarith
    have hzero : B.K * (1 - B.alpha) = 0 := by nlinarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd h1 (ne_of_gt B.K_pos)
    · linarith
  · intro hα
    exact zero_inhibitor_agreement B hα S

/-! ## Strict-inhibition regime: separation -/

/-- **主结果 (3)：严格抑制区的分离**（中文）。当 `1 < α`（真正的抑制）时，在桥参数
下左端竞争性速率在**每个**正底物浓度处严格低于 QSSA 速率；差值来自表观
Michaelis 常数由 `K` 抬升到 `α·K`。

**(3) Separation in the strict-inhibition regime.** For `1 < α` (genuine
inhibition) the competitive rate is strictly below the QSSA rate at every
positive substrate concentration; the gap is exactly the apparent
Michaelis-constant shift `K ↦ α·K`. -/
theorem strict_separation (B : MatchedBridge) (hα : 1 < B.alpha) {S : ℝ}
    (hS : 0 < S) : B.leftRate S < B.rightRate S := by
  rw [B.rightRate_eq_shared S]
  unfold MatchedBridge.leftRate MatchedBridge.sharedMmRate
  exact COMP.inhibited_rate_lt_uninhibited_mm B.V_pos B.K_pos hS hα

/-- 严格分离区所有正底物处成立（中文，便于引用）。

Separation holds at all positive substrate concentrations. -/
theorem separation_all_positive (B : MatchedBridge) (hα : 1 < B.alpha) :
    ∀ S : ℝ, 0 < S → B.leftRate S < B.rightRate S :=
  fun _ hS => strict_separation B hα hS

/-! ## Family-level decode -/

/-- **主结果 (4)：表观参数解码**（中文）。左端竞争性速率就是 QSSA 闭式
`V_max·S/(K_m+S)` 在 `V_max := M.Vmax = V`、`K_m := α·K` 处的取值。这是参数空间的
重参数化：它把 QSSA 卡的 `K_m` 换成左端卡片的表观 Michaelis 常数，并不声称两侧的
`K_m` 相同（后者只在 `α = 1` 时成立，见 `agreement_iff`）。

**(4) Apparent-parameter decode.** The competitive rate is the QSSA closed form
`V_max·S/(K_m+S)` evaluated at `V_max := M.Vmax = V` and `K_m := α·K`.  This is a
parameter-space reparametrization: it replaces the QSSA card's `K_m` by the
competitive card's apparent Michaelis constant.  It does not claim that the two
`K_m` values coincide; that happens only at `α = 1` (`agreement_iff`). -/
theorem decode_apparent_km (B : MatchedBridge) (S : ℝ) :
    B.leftRate S = B.M.Vmax * S / (B.decodedKm + S) :=
  B.leftRate_eq_decoded_qssa_form S

/-- QSSA 速率等于共享的未抑制 Michaelis–Menten 形式（中文）。

The QSSA rate equals the shared uninhibited Michaelis–Menten form. -/
theorem qssa_rate_shared_form (B : MatchedBridge) (S : ℝ) :
    B.rightRate S = COMP.mmRate B.V B.K S :=
  B.rightRate_eq_shared S

/-! ## Boundary and asymptotic clauses -/

/-- **主结果 (5)：`S = 0` 是平凡一致点**（中文）。在任意 `α` 下两侧速率在零底物
处都为 `0`，故该点不含判别信息；`agreement_iff` 因此把判据限制在 `S > 0`。

**(5) `S = 0` is a trivial agreement point.** For every `α` both rates vanish at
zero substrate, so this point carries no information; `agreement_iff` therefore
restricts its criterion to `S > 0`. -/
theorem zero_substrate_agreement (B : MatchedBridge) : B.leftRate 0 = B.rightRate 0 := by
  rw [B.rightRate_eq_shared 0]
  unfold MatchedBridge.leftRate MatchedBridge.sharedMmRate COMP.competitiveRate COMP.mmRate
  simp

/-- **主结果 (6)：饱和渐近线上的一致**（中文）。对**任意** `α`，两侧速率之差在
`S → ∞` 时趋于 `0`，公共极限值为共享的 `V`（左端 `COMP.competitiveRate_tendsto`，
右端 `QSSA.Mechanism.qssaRate_tendsto_atTop` 加上桥前提 `V = M.Vmax`）。因此速率可观测
的区分只能出现在有限的 `S` 处，而不能由饱和渐近线给出。

**(6) Agreement on the saturation asymptote.** For **every** `α` the difference of
the two rates tends to `0` as `S → ∞`, both sharing the limit `V` (left:
`COMP.competitiveRate_tendsto`; right: `QSSA.Mechanism.qssaRate_tendsto_atTop`
combined with the bridge premise `V = M.Vmax`).  Distinguishing the two rate
observables is therefore a finite-substrate phenomenon only. -/
theorem tendsto_difference_zero (B : MatchedBridge) :
    Filter.Tendsto (fun S : ℝ => B.leftRate S - B.rightRate S) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun S : ℝ => B.leftRate S) Filter.atTop (nhds B.V) :=
    COMP.competitiveRate_tendsto B.V B.K B.alpha
  have h2 : Filter.Tendsto (fun S : ℝ => B.rightRate S) Filter.atTop (nhds B.M.Vmax) :=
    QSSA.Mechanism.qssaRate_tendsto_atTop B.M
  have h3 : Filter.Tendsto (fun S : ℝ => B.leftRate S - B.rightRate S) Filter.atTop
      (nhds (B.V - B.M.Vmax)) := Filter.Tendsto.sub h1 h2
  simpa [B.V_eq] using h3

/-- 严格抑制区的不可区分性排除（中文）：`1 < α` 时任何正底物读数都不相等。

No indistinguishability in the strict-inhibition regime: for `1 < α` the two
readings differ at every positive substrate concentration. -/
theorem not_agreement_of_one_lt (B : MatchedBridge) (hα : 1 < B.alpha) {S : ℝ}
    (hS : 0 < S) : B.leftRate S ≠ B.rightRate S :=
  ne_of_lt (strict_separation B hα hS)

/-! ## Bundled main result -/

/-- **主声明 `ChemRelation.Result`**（中文）：在显式匹配参数桥 `B` 下，
(1) `α = 1` 时两侧速率恒等；(2) 任一正底物单点相等当且仅当 `α = 1`；
(3) `1 < α` 时左端严格低于右端；(4) 左端速率等于 QSSA 闭式在
`K_m := α·K` 处的取值，且 (5) 右端速率等于共享的 `V·S/(K+S)`。
全部结论都是条件于桥 `B` 的定理，桥前提 `V = M.Vmax`、`K = M.Km`、`0 < α`
作为显式字段保留。

**Main declaration `ChemRelation.Result`.** Under the explicit
matched-parameter bridge `B`: (1) the two rate functions agree identically at
`α = 1`; (2) at any single positive substrate concentration equality holds iff
`α = 1`; (3) for `1 < α` the left rate is strictly below the right one;
(4) the left rate equals the QSSA closed form at `K_m := α·K`; and (5) the right
rate equals the shared `V·S/(K+S)`.  Every clause is conditional on `B`, whose
bridge premises `V = M.Vmax`, `K = M.Km`, `0 < α` are kept as explicit fields. -/
theorem Result (B : MatchedBridge) :
    (∀ S : ℝ, B.alpha = 1 → B.leftRate S = B.rightRate S) ∧
    (∀ S : ℝ, 0 < S → (B.leftRate S = B.rightRate S ↔ B.alpha = 1)) ∧
    (∀ S : ℝ, 0 < S → 1 < B.alpha → B.leftRate S < B.rightRate S) ∧
    (∀ S : ℝ, B.leftRate S = B.M.Vmax * S / (B.decodedKm + S)) ∧
    (∀ S : ℝ, B.rightRate S = COMP.mmRate B.V B.K S) :=
  ⟨fun S hα => zero_inhibitor_agreement B hα S,
   fun _S hS => agreement_iff B hS,
   fun _S hS hα => strict_separation B hα hS,
   fun S => decode_apparent_km B S,
   fun S => qssa_rate_shared_form B S⟩

/-! ## Concrete non-empty witnesses -/

namespace Examples

open QSSA

/-- 具体见证桥（中文）：QSSA 机制 `k₁ = 1`、`k₋₁ = 1`、`k₂ = 2`、`E_T = 1`
（故 `K_m = 3`、`V_max = 2`），共享 `V = 2`、`K = 3`，竞争性抑制因子 `α = 2`
（`1 < α`，严格抑制区）。

Concrete witness bridge: the accepted QSSA example mechanism
(`k₁ = 1`, `k₋₁ = 1`, `k₂ = 2`, `E_T = 1`, hence `K_m = 3`, `V_max = 2`) with
shared `V = 2`, `K = 3` and competitive inhibition factor `α = 2`
(`1 < α`, strict-inhibition regime). -/
def inhibitedBridge : MatchedBridge where
  M := QSSA.Examples.exampleMechanism
  V := 2
  K := 3
  alpha := 2
  V_eq := QSSA.Examples.exampleMechanism_Vmax.symm
  K_eq := QSSA.Examples.exampleMechanism_Km.symm
  alpha_pos := by norm_num

/-- 具体见证桥的零抑制剂切片（中文）：同一机制与同一 `V`、`K`，但 `α = 1`。

Zero-inhibitor slice of the same witness bridge: same mechanism, same `V`, `K`,
with `α = 1`. -/
def uninhibitedBridge : MatchedBridge where
  M := QSSA.Examples.exampleMechanism
  V := 2
  K := 3
  alpha := 1
  V_eq := QSSA.Examples.exampleMechanism_Vmax.symm
  K_eq := QSSA.Examples.exampleMechanism_Km.symm
  alpha_pos := by norm_num

/-- 见证值（中文）：QSSA 速率在 `S = 3` 处等于 `1`。

Witness value: the QSSA rate at `S = 3` equals `1`. -/
theorem inhibited_right_rate_three : inhibitedBridge.rightRate 3 = 1 := by
  unfold MatchedBridge.rightRate inhibitedBridge QSSA.Mechanism.qssaRate
    QSSA.Mechanism.qssaES QSSA.Mechanism.Km QSSA.Examples.exampleMechanism
  norm_num

/-- 见证值（中文）：竞争性速率在 `S = 3`、`α = 2` 处等于 `2/3`。

Witness value: the competitive rate at `S = 3`, `α = 2` equals `2/3`. -/
theorem inhibited_left_rate_three : inhibitedBridge.leftRate 3 = 2 / 3 := by
  unfold MatchedBridge.leftRate inhibitedBridge COMP.competitiveRate
  norm_num

/-- 具体分离见证（中文）：同一机制、同一 `V`、`K`，`α = 2` 时
`v_C(3) = 2/3 < 1 = v_Q(3)`。

Concrete separation witness: same mechanism, same `V`, `K`; at `α = 2` we have
`v_C(3) = 2/3 < 1 = v_Q(3)`. -/
theorem inhibited_strict_separation :
    inhibitedBridge.leftRate 3 < inhibitedBridge.rightRate 3 := by
  rw [inhibited_left_rate_three, inhibited_right_rate_three]
  norm_num

/-- 具体判定见证（中文）：`α = 2` 时在 `S = 3` 处两侧读数可区分。

Concrete decision witness: at `α = 2` the two readings are distinguishable at
`S = 3`. -/
theorem inhibited_not_agreement : inhibitedBridge.leftRate 3 ≠ inhibitedBridge.rightRate 3 := by
  rw [inhibited_left_rate_three, inhibited_right_rate_three]
  norm_num

/-- 具体一致性见证（中文）：`α = 1` 时同一机制在 `S = 3` 处两侧速率均为 `1`。

Concrete agreement witness: at `α = 1` both rates equal `1` at `S = 3`. -/
theorem uninhibited_agreement_value :
    uninhibitedBridge.leftRate 3 = uninhibitedBridge.rightRate 3 ∧
      uninhibitedBridge.rightRate 3 = 1 := by
  refine ⟨zero_inhibitor_agreement uninhibitedBridge rfl 3, ?_⟩
  unfold MatchedBridge.rightRate uninhibitedBridge QSSA.Mechanism.qssaRate
    QSSA.Mechanism.qssaES QSSA.Mechanism.Km QSSA.Examples.exampleMechanism
  norm_num

end Examples

end ChemRelation
