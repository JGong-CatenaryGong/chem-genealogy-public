/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Statements module: the results claimed by the Theory Card.
  陈述模块：理论卡所声明的结果.

  Theory Card (statement_en): For positive V, K, S, and α, the
  competitive-inhibition rate is v = V S/(α K + S). This is the
  mixed-inhibition law v = V S/(α K + β S) with β=1. Consequently the
  apparent Michaelis constant is αK and the maximum velocity remains V.
  The statement is conditional on the rapid-equilibrium Michaelis-Menten
  mechanism with a single substrate and a competitive inhibitor; it does not
  cover cooperative or allosteric kinetics.

  Theory Card (statement_zh): 对正的 V、K、S、α，竞争性抑制速率为
  v=VS/(αK+S)。这是混合抑制速率律 v=VS/(αK+βS) 在 β=1 时的特例，因此表观
  Michaelis 常数为 αK，最大速率仍为 V。该结论以单底物、快速平衡
  Michaelis–Menten 机制和竞争性抑制剂为前提，不覆盖协同或别构动力学。

  Results / 结果:
  * `competitive_inhibition_law` — the primary card statement: rate law,
    `β = 1` mixed-law specialization, apparent parameters `(V, αK)`, strict
    upper bound `V`, and the substrate asymptote `V`;
  * `competitive_rate_of_mixed_beta_one`, `competitive_apparent_parameters`,
    `competitive_half_saturation`, `competitive_half_iff`,
    `competitive_asymptote` — the individual card clauses;
  * `competitive_rate_lt_maxVelocity`, `competitive_rate_strictMonoOn`,
    `inhibited_rate_lt_uninhibited`, `inhibitor_raises_apparentKm` — the
    qualitative content "raises the apparent Michaelis constant without
    changing the maximum velocity";
  * `rapidEquilibrium_law`, `rapidEquilibrium_apparentKm`,
    `rapidEquilibrium_apparentKm_gt`, `rapidEquilibrium_rate_tendsto`,
    `rapidEquilibrium_rate_lt_Vmax`, `rapidEquilibrium_rate_lt_uninhibited`,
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

namespace COMP

/-! ## The primary card statement -/

/-- **Card statement (primary).** For positive `V, K, S, α`, the
competitive-inhibition rate is `v = V S/(α K + S)`.  It is the mixed-inhibition
law at `β = 1`; its apparent Michaelis constant is `α K`; its apparent maximum
velocity is `V`; it stays strictly below `V` at finite positive substrate and
tends to `V` as `S → ∞`. -/
theorem competitive_inhibition_law {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    competitiveRate V K S α = mixedRate V K S α 1 ∧
    competitiveRate V K S α = V * S / (α * K + S) ∧
    competitiveRate V K S α = mmRate (apparentVmax V 1) (apparentKm K α 1) S ∧
    apparentVmax V 1 = V ∧
    apparentKm K α 1 = α * K ∧
    competitiveRate V K S α < V ∧
    Filter.Tendsto (fun S' : ℝ => competitiveRate V K S' α) Filter.atTop (nhds V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact competitiveRate_eq_mixedRate V K S α
  · rfl
  · exact competitiveRate_eq_mmRate V K S α
  · exact apparentVmax_one V
  · exact apparentKm_one K α
  · exact competitiveRate_lt_maxVelocity hV hK hS hα
  · exact competitiveRate_tendsto V K α

/-! ## The individual card clauses -/

/-- **Card statement.** The competitive-inhibition rate is the mixed-inhibition
law with `β = 1`. -/
theorem competitive_rate_of_mixed_beta_one {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    mixedRate V K S α 1 = competitiveRate V K S α :=
  (competitiveRate_eq_mixedRate V K S α).symm

/-- **Card statement.** The competitive-inhibition rate is the
Michaelis–Menten law with apparent maximum velocity `V` and apparent
Michaelis constant `α K`. -/
theorem competitive_apparent_parameters {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    apparentVmax V 1 = V ∧
    apparentKm K α 1 = α * K ∧
    competitiveRate V K S α = mmRate (apparentVmax V 1) (apparentKm K α 1) S :=
  ⟨apparentVmax_one V, apparentKm_one K α, competitiveRate_eq_mmRate V K S α⟩

/-- **Operational anchor.** At substrate concentration equal to the apparent
Michaelis constant `α K`, the competitive-inhibition rate is exactly half of
the maximum velocity `V`. -/
theorem competitive_half_saturation {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    competitiveRate V K (apparentKm K α 1) α = V / 2 :=
  (competitiveRate_half_iff (S := apparentKm K α 1) hV hK hα
    (le_of_lt (apparentKm_pos hK hα))).mpr rfl

/-- **Card statement.** The apparent Michaelis constant `α K` is exactly the
substrate concentration at which the rate is half-maximal. -/
theorem competitive_half_iff {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) (hS : 0 ≤ S) :
    competitiveRate V K S α = V / 2 ↔ S = apparentKm K α 1 :=
  competitiveRate_half_iff hV hK hα hS

/-- **Card statement.** The maximum velocity remains `V`: it is the substrate
asymptote of the competitive-inhibition rate. -/
theorem competitive_asymptote {V K α : ℝ} :
    Filter.Tendsto (fun S => competitiveRate V K S α) Filter.atTop
      (nhds (apparentVmax V 1)) := by
  simpa [apparentVmax] using competitiveRate_tendsto V K α

/-- **Card statement.** At every finite positive substrate concentration the
competitive-inhibition rate is strictly below the maximum velocity `V`. -/
theorem competitive_rate_lt_maxVelocity {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    competitiveRate V K S α < V :=
  competitiveRate_lt_maxVelocity hV hK hS hα

/-- **Card statement.** The competitive-inhibition rate is strictly increasing
in the substrate concentration on `S ≥ 0`. -/
theorem competitive_rate_strictMonoOn {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    StrictMonoOn (fun S : ℝ => competitiveRate V K S α) (Set.Ici 0) :=
  competitiveRate_strictMonoOn hV hK hα

/-! ## Inhibitor raises the apparent Michaelis constant without changing `V` -/

/-- **Card statement.** An inhibitor with `α > 1` strictly lowers the rate at
fixed positive substrate concentration, consistently with raising the apparent
Michaelis constant. -/
theorem inhibited_rate_lt_uninhibited {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    competitiveRate V K S α < competitiveRate V K S 1 :=
  competitiveRate_lt_uninhibited hV hK hS hα

/-- **Card statement.** The same comparison against the uninhibited
Michaelis–Menten rate `V S/(K + S)`. -/
theorem inhibited_rate_lt_uninhibited_mm {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    competitiveRate V K S α < mmRate V K S := by
  rw [← competitiveRate_one_eq_mmRate]
  exact competitiveRate_lt_uninhibited hV hK hS hα

/-- **Card statement.** An inhibition factor `α ≥ 1` does not decrease the
apparent Michaelis constant relative to `K`. -/
theorem inhibitor_raises_apparentKm {K α : ℝ} (hK : 0 < K) (hα : 1 ≤ α) :
    K ≤ apparentKm K α 1 :=
  apparentKm_ge_of_one_le hK hα

/-! ## Rapid-equilibrium mechanism-level statements -/

/-- **Card statement (mechanism).** In the rapid-equilibrium single-site
competitive mechanism the product-formation rate is the mixed-inhibition law
at `β = 1` and the competitive-inhibition rate with `α = 1 + I/K_i`. -/
theorem rapidEquilibrium_law (M : RapidEquilibrium) {S : ℝ} (hS : 0 ≤ S) :
    M.rate S = mixedRate M.Vmax M.Ks S M.alpha 1 ∧
    M.rate S = competitiveRate M.Vmax M.Ks S M.alpha :=
  ⟨M.rate_eq_mixedRate S hS, M.rate_eq_competitiveRate S hS⟩

/-- **Card statement (mechanism).** The mechanism apparent Michaelis constant
is `K_s (1 + I/K_i)`. -/
theorem rapidEquilibrium_apparentKm (M : RapidEquilibrium) :
    apparentKm M.Ks M.alpha 1 = M.Ks * (1 + M.I / M.Ki) :=
  M.apparentKm_eq

/-- **Card statement (mechanism).** A positive inhibitor concentration strictly
raises the apparent Michaelis constant above the uninhibited `K_s`. -/
theorem rapidEquilibrium_apparentKm_gt (M : RapidEquilibrium) (hI : 0 < M.I) :
    M.Ks < apparentKm M.Ks M.alpha 1 :=
  M.apparentKm_gt_Ks hI

/-- **Card statement (mechanism).** The mechanism maximum velocity remains
`V_max`, whatever the inhibitor concentration. -/
theorem rapidEquilibrium_rate_tendsto (M : RapidEquilibrium) :
    Filter.Tendsto (fun S => M.rate S) Filter.atTop (nhds M.Vmax) :=
  M.rate_tendsto

/-- **Card statement (mechanism).** The mechanism rate stays strictly below
`V_max` at finite positive substrate concentration. -/
theorem rapidEquilibrium_rate_lt_Vmax (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 < S) : M.rate S < M.Vmax :=
  M.rate_lt_Vmax hS

/-- **Card statement (mechanism).** A positive inhibitor concentration strictly
lowers the mechanism rate relative to the uninhibited Michaelis–Menten rate at
the same substrate concentration. -/
theorem rapidEquilibrium_rate_lt_uninhibited (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 < S) (hI : 0 < M.I) : M.rate S < mmRate M.Vmax M.Ks S :=
  M.rate_lt_uninhibited hS hI

/-- **Card statement (mechanism).** The free-enzyme, ES and EI fractions sum
to one: the mechanism conserves total enzyme. -/
theorem rapidEquilibrium_enzyme_conservation (M : RapidEquilibrium) {S : ℝ}
    (hS : 0 ≤ S) :
    M.freeFraction S + M.esFraction S + M.eiFraction S = 1 :=
  M.fraction_sum hS

end COMP
