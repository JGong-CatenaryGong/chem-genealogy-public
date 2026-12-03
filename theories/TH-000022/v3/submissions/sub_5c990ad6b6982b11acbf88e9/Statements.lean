/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Statements module: the results claimed by the Theory Card.
  陈述模块：理论卡所声明的结果.

  Theory Card (statement_en): For positive V, K, S, and α, the uncompetitive
  rate is v = V S/(K+α S), obtained from the mixed-inhibition law with α=1.
  Both the apparent maximum velocity V/α and the apparent Michaelis constant
  K/α are reduced by the same factor α. The statement assumes the
  rapid-equilibrium single-site model and ideal uncompetitive behavior; it
  does not cover partial mechanisms.

  Theory Card (statement_zh): 对正的 V、K、S、α，反竞争性抑制速率为
  v=VS/(K+αS)，由混合抑制速率律取 α=1 得到。表观最大速率 V/α 与表观
  Michaelis 常数 K/α 都按同一因子 α 降低。该结论假设快速平衡单位点模型和
  理想反竞争行为，不覆盖部分抑制机制。

  Results / 结果:
  * `uncompetitive_inhibition_law` — the primary card statement: rate law,
    mixed-law specialization, apparent parameters `(V/α, K/α)`, strict upper
    bound `V/α`, and the substrate asymptote `V/α`;
  * `uncompetitive_rate_of_mixed_alpha_one`, `uncompetitive_apparent_parameters`,
    `uncompetitive_half_saturation`, `uncompetitive_half_iff`,
    `uncompetitive_asymptote` — the individual card clauses;
  * `uncompetitive_rate_lt_apparentVmax`, `uncompetitive_rate_strictMonoOn`,
    `uncompetitive_rate_strictAnti_alpha`, `apparent_parameters_same_factor`,
    `apparent_parameters_lower_of_one_lt`, `inhibited_rate_lt_uninhibited`,
    `inhibited_rate_lt_uninhibited_mm` — the qualitative content "both apparent
    parameters are lowered by the same factor α";
  * `rapidEquilibrium_law`, `rapidEquilibrium_apparentParameters`,
    `rapidEquilibrium_apparentParameters_lt`, `rapidEquilibrium_rate_tendsto`,
    `rapidEquilibrium_rate_lt_apparentVmax`,
    `rapidEquilibrium_rate_lt_uninhibited`,
    `rapidEquilibrium_enzyme_conservation` — the card's rapid-equilibrium
    single-site mechanism derivation with `α = 1 + I/K_i`.

  The card-facing theorems carry the full positivity bundle `0 < V, K, S, α`
  even where a proof uses only part of it, so that signatures uniformly state
  the card's declared regime.  The unused-variable linter is disabled for
  this file.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

set_option linter.unusedVariables false

namespace UNCOMP

/-! ## The primary card statement -/

/-- **Card statement (primary).** For positive `V, K, S, α`, the
uncompetitive-inhibition rate is `v = V S/(K + α S)`.  It is the
mixed-inhibition law at free-enzyme factor `1` and ES factor `α`; its apparent
maximum velocity is `V/α`, its apparent Michaelis constant is `K/α`; it stays
strictly below `V/α` at finite positive substrate and tends to `V/α` as
`S → ∞`. -/
theorem uncompetitive_inhibition_law {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    uncompetitiveRate V K S α = mixedRate V K S 1 α ∧
    uncompetitiveRate V K S α = V * S / (K + α * S) ∧
    uncompetitiveRate V K S α =
      mmRate (apparentVmax V α) (apparentKm K 1 α) S ∧
    apparentVmax V α = V / α ∧
    apparentKm K 1 α = K / α ∧
    uncompetitiveRate V K S α < apparentVmax V α ∧
    Filter.Tendsto (fun S' : ℝ => uncompetitiveRate V K S' α) Filter.atTop
      (nhds (apparentVmax V α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact uncompetitiveRate_eq_mixedRate V K S α
  · exact uncompetitiveRate_eq_form V K S α
  · exact uncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)
  · exact apparentVmax_eq V α
  · exact apparentKm_eq K α
  · exact uncompetitiveRate_lt_apparentVmax hV hK hS hα
  · exact uncompetitiveRate_tendsto V K α (ne_of_gt hα)

/-! ## The individual card clauses -/

/-- **Card statement.** The uncompetitive rate is the mixed-inhibition law at
free-enzyme factor `1` and ES factor `α`. -/
theorem uncompetitive_rate_of_mixed_alpha_one {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    mixedRate V K S 1 α = uncompetitiveRate V K S α :=
  (uncompetitiveRate_eq_mixedRate V K S α).symm

/-- **Card statement.** The uncompetitive rate is the Michaelis–Menten law
with apparent maximum velocity `V/α` and apparent Michaelis constant `K/α`. -/
theorem uncompetitive_apparent_parameters {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    apparentVmax V α = V / α ∧
    apparentKm K 1 α = K / α ∧
    uncompetitiveRate V K S α =
      mmRate (apparentVmax V α) (apparentKm K 1 α) S :=
  ⟨apparentVmax_eq V α, apparentKm_eq K α,
    uncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)⟩

/-- **Operational anchor.** At substrate concentration equal to the apparent
Michaelis constant `K/α`, the uncompetitive rate is exactly half of the
apparent maximum velocity `V/α`. -/
theorem uncompetitive_half_saturation {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    uncompetitiveRate V K (apparentKm K 1 α) α = apparentVmax V α / 2 :=
  uncompetitiveRate_half (ne_of_gt hK) (ne_of_gt hα)

/-- **Card statement.** The apparent Michaelis constant `K/α` is exactly the
substrate concentration at which the rate is half of `V/α`. -/
theorem uncompetitive_half_iff {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) (hS : 0 ≤ S) :
    uncompetitiveRate V K S α = apparentVmax V α / 2 ↔
      S = apparentKm K 1 α :=
  uncompetitiveRate_half_iff hV hK hα hS

/-- **Card statement.** The apparent maximum velocity `V/α` is the substrate
asymptote of the uncompetitive rate. -/
theorem uncompetitive_asymptote {V K α : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < α) :
    Filter.Tendsto (fun S => uncompetitiveRate V K S α) Filter.atTop
      (nhds (apparentVmax V α)) :=
  uncompetitiveRate_tendsto V K α (ne_of_gt hα)

/-- **Card statement.** At every finite positive substrate concentration the
uncompetitive rate is strictly below the apparent maximum velocity `V/α`. -/
theorem uncompetitive_rate_lt_apparentVmax {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    uncompetitiveRate V K S α < apparentVmax V α :=
  uncompetitiveRate_lt_apparentVmax hV hK hS hα

/-- **Card statement.** The uncompetitive rate is strictly increasing in the
substrate concentration on `S ≥ 0`. -/
theorem uncompetitive_rate_strictMonoOn {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    StrictMonoOn (fun S : ℝ => uncompetitiveRate V K S α) (Set.Ici 0) :=
  uncompetitiveRate_strictMonoOn hV hK hα

/-- **Card statement.** Increasing the uncompetitive factor `α` strictly
lowers the rate at fixed positive substrate concentration. -/
theorem uncompetitive_rate_strictAnti_alpha {V K S α₁ α₂ : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    uncompetitiveRate V K S α₂ < uncompetitiveRate V K S α₁ :=
  uncompetitiveRate_strictAnti_alpha hV hK hS hα₁ hα₁₂

/-! ## Both apparent parameters are lowered by the same factor -/

/-- **Card statement.** The apparent maximum velocity `V/α` and the apparent
Michaelis constant `K/α` are divided by the same factor `α`: their ratios to
the uninhibited values `V` and `K` are equal. -/
theorem apparent_parameters_same_factor {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    apparentVmax V α / V = apparentKm K 1 α / K :=
  apparent_parameters_ratio_eq hV hK hα

/-- **Card statement.** For an inhibition factor `α > 1` both apparent
parameters are strictly reduced relative to their uninhibited values. -/
theorem apparent_parameters_lower_of_one_lt {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 1 < α) :
    apparentVmax V α < V ∧ apparentKm K 1 α < K :=
  ⟨apparentVmax_lt_V_of_one_lt hV hα, apparentKm_lt_K_of_one_lt hK hα⟩

/-- **Card statement.** An inhibitor with `α > 1` strictly lowers the
uncompetitive rate relative to the uninhibited `α = 1` law. -/
theorem inhibited_rate_lt_uninhibited {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    uncompetitiveRate V K S α < uncompetitiveRate V K S 1 :=
  uncompetitiveRate_lt_uninhibited hV hK hS hα

/-- **Card statement.** The same comparison against the uninhibited
Michaelis–Menten rate `V S/(K + S)`. -/
theorem inhibited_rate_lt_uninhibited_mm {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    uncompetitiveRate V K S α < mmRate V K S :=
  uncompetitiveRate_lt_mmRate hV hK hS hα

/-! ## Rapid-equilibrium mechanism-level statements -/

/-- **Card statement (mechanism).** In the rapid-equilibrium single-site
uncompetitive mechanism the product-formation rate is the mixed-inhibition
law at free-enzyme factor `1` and the uncompetitive rate with
`α = 1 + I/K_i`. -/
theorem rapidEquilibrium_law (M : RapidEquilibrium) {S : ℝ} (hS : 0 ≤ S) :
    M.rate S = mixedRate M.Vmax M.Ks S 1 M.alpha ∧
    M.rate S = uncompetitiveRate M.Vmax M.Ks S M.alpha :=
  ⟨M.rate_eq_mixedRate S hS, M.rate_eq_uncompetitiveRate S hS⟩

/-- **Card statement (mechanism).** The mechanism's apparent parameters are
`V_max/α` and `K_s/α`, and the mechanism rate is their Michaelis–Menten form. -/
theorem rapidEquilibrium_apparentParameters (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 ≤ S) :
    apparentVmax M.Vmax M.alpha = M.Vmax / M.alpha ∧
    apparentKm M.Ks 1 M.alpha = M.Ks / M.alpha ∧
    M.rate S =
      mmRate (apparentVmax M.Vmax M.alpha) (apparentKm M.Ks 1 M.alpha) S :=
  ⟨(M.apparentParameters_eq).1, (M.apparentParameters_eq).2,
    M.rate_eq_mmRate S hS⟩

/-- **Card statement (mechanism).** A positive inhibitor concentration
strictly lowers both apparent parameters below `V_max` and `K_s`. -/
theorem rapidEquilibrium_apparentParameters_lt (M : RapidEquilibrium)
    (hI : 0 < M.I) :
    apparentVmax M.Vmax M.alpha < M.Vmax ∧
      apparentKm M.Ks 1 M.alpha < M.Ks :=
  ⟨M.apparentVmax_lt_Vmax hI, M.apparentKm_lt_Ks hI⟩

/-- **Card statement (mechanism).** The mechanism rate tends to its apparent
maximum velocity `V_max/α` as `S → ∞`. -/
theorem rapidEquilibrium_rate_tendsto (M : RapidEquilibrium) :
    Filter.Tendsto (fun S => M.rate S) Filter.atTop
      (nhds (apparentVmax M.Vmax M.alpha)) :=
  M.rate_tendsto

/-- **Card statement (mechanism).** The mechanism rate stays strictly below
its apparent maximum velocity at finite positive substrate concentration. -/
theorem rapidEquilibrium_rate_lt_apparentVmax (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 < S) : M.rate S < apparentVmax M.Vmax M.alpha :=
  M.rate_lt_apparentVmax hS

/-- **Card statement (mechanism).** A positive inhibitor concentration strictly
lowers the mechanism rate relative to the uninhibited Michaelis–Menten rate at
the same substrate concentration. -/
theorem rapidEquilibrium_rate_lt_uninhibited (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 < S) (hI : 0 < M.I) : M.rate S < mmRate M.Vmax M.Ks S :=
  M.rate_lt_uninhibited hS hI

/-- **Card statement (mechanism).** The free-enzyme, ES and ESI fractions sum
to one: the mechanism conserves total enzyme. -/
theorem rapidEquilibrium_enzyme_conservation (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 ≤ S) :
    M.freeFraction S + M.esFraction S + M.esiFraction S = 1 :=
  M.fraction_sum hS

end UNCOMP
