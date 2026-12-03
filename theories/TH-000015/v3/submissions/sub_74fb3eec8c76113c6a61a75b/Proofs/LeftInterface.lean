/-
  INTERFACE COPY (left endpoint) — THEORY TH-000015, Competitive Inhibition
  (竞争性抑制), version 3.

  Source of this copy:
  * accepted formalization submission: sub_c605f2a376e390287a20cb26
  * repository path: theories/TH-000015/v3/submissions/sub_c605f2a376e390287a20cb26
  * repo commit: 6790fd429f748674e7746df2a19fcccd780a3ae8
  * accepted module name: `Theory` (manifest.module = Theory)
  * accepted primary declaration: `COMP.competitive_inhibition_law`

  Why a copy: the accepted root module is named `Theory`, and relation
  discipline (v2, §3) asks for a source-annotated interface copy instead of
  importing an accepted root module directly.  The declarations below are
  copied verbatim from the accepted artifact's `Definitions.lean`,
  `Proofs/Basic.lean`, `Proofs/Mechanism.lean`, `Proofs/Examples.lean` and
  `Statements.lean`, concatenated in their original dependency order.
  Names, namespaces, signatures and proof texts are unchanged; only the
  internal module imports are hoisted to the top of this file.

  Copied declarations of interest:
  * definitions `COMP.mmRate`, `COMP.mixedRate`, `COMP.competitiveRate`,
    `COMP.apparentVmax`, `COMP.apparentKm`, `COMP.alphaOfInhibitor`,
    `COMP.competitiveRateLaw`, `COMP.mixedRateLaw`, `COMP.RapidEquilibrium`;
  * algebraic core of `Proofs.Basic`, including
    `COMP.competitiveRate_eq_mixedRate`, `COMP.competitiveRate_eq_mmRate`,
    `COMP.competitiveRate_one_eq_mmRate`, `COMP.competitiveRate_half_iff`,
    `COMP.competitiveRate_tendsto`, `COMP.competitiveRate_lt_maxVelocity`;
  * rapid-equilibrium mechanism results `COMP.rapidEquilibrium_*`;
  * concrete witnesses `COMP.Examples.*`;
  * card statements `COMP.competitive_inhibition_law` and the individual
    card clauses.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas



/-! ### Copied from accepted module `Definitions.lean` -/

/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，竞争性抑制速率为 v=VS/(αK+S)。这是混合抑制速率律
  v=VS/(αK+βS) 在 β=1 时的特例，因此表观 Michaelis 常数为 αK，最大速率仍为 V。
  该结论以单底物、快速平衡 Michaelis–Menten 机制和竞争性抑制剂为前提，
  不覆盖协同或别构动力学。

  Theory Card (statement_en):
  For positive V, K, S, and α, the competitive-inhibition rate is
  v = V S/(α K + S). This is the mixed-inhibition law v = V S/(α K + β S)
  with β=1. Consequently the apparent Michaelis constant is αK and the
  maximum velocity remains V. The statement is conditional on the
  rapid-equilibrium Michaelis-Menten mechanism with a single substrate and a
  competitive inhibitor; it does not cover cooperative or allosteric kinetics.

  What this module fixes / 本模块固定的对象:
  * `mmRate` — the Michaelis–Menten saturation form `V S/(K + S)`.
  * `mixedRate` — the mixed-inhibition rate law `V S/(α K + β S)`; the factor
    `α` weights the free-enzyme substrate-affinity pathway and `β` the
    ES-complex pathway.
  * `competitiveRate` — the competitive-inhibition rate `V S/(α K + S)`, i.e.
    the mixed-inhibition law at `β = 1`.
  * `apparentVmax` — the apparent maximum velocity `V/β` of the mixed law.
  * `apparentKm` — the apparent Michaelis constant `α K/β` of the mixed law.
  * `alphaOfInhibitor` — the rapid-equilibrium apparent factor
    `α = 1 + I/K_i` of a competitive inhibitor with concentration `I` and
    dissociation constant `K_i`.
  * `competitiveRateLaw` and `mixedRateLaw` — the same rate laws packed into
    the shared kernel `ChemLean.Kernel.RateLaw` interface.
  * `RapidEquilibrium` — a rapid-equilibrium single-site competitive
    mechanism: substrate binding `E + S ⇌ ES` and inhibitor binding
    `E + I ⇌ EI` compete for the same free enzyme, the enzyme is conserved,
    and the rate is the catalytic capacity times the ES fraction.  Its kernel
    binding equilibria are carried by `ChemLean.Kernel.PreEquilibriumApprox`.
  * `RapidEquilibrium.Ks`, `.Ki`, `.alpha`, `.D`, `.freeFraction`,
    `.esFraction`, `.eiFraction`, `.rate`, `.rateLaw` — the derived binding
    constants, apparent factor, equilibrium denominator, enzyme fractions and
    the product-formation rate.

  Units / 单位: `V` and `Vmax` in mol/(L·s); `K`, `K_m`, `K_s`, `K_i`, `S`,
  `I` in mol/L; `α`, `β` dimensionless.  All quantities are bare reals in one
  coherent molar unit system; Lean performs no unit conversion.  The rate is
  the extent-based product-formation rate of the shared kernel convention.

  Scope / 范围: the algebraic rate-law definitions below introduce no
  physical premise beyond the card's declared parameters.  The mechanism
  structure carries every modelling assumption as an explicit field or
  hypothesis.  No cooperativity, allostery or multi-substrate kinetics is
  represented.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.
-/

namespace COMP

open ChemLean.Kernel

/-! ## Michaelis–Menten and inhibition rate forms -/

/-- Michaelis–Menten saturation rate `v = V · S / (K + S)` with maximum-velocity
parameter `V` and Michaelis-constant parameter `K`. -/
noncomputable def mmRate (V K S : ℝ) : ℝ := V * S / (K + S)

/-- Mixed-inhibition rate law `v = V · S / (α K + β S)`: the factor `α` weights
the free-enzyme substrate-affinity pathway and `β` the ES-complex pathway.
The competitive-inhibition case is `β = 1`. -/
noncomputable def mixedRate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- Competitive-inhibition rate law `v = V · S / (α K + S)`: the
mixed-inhibition law at `β = 1`. -/
noncomputable def competitiveRate (V K S α : ℝ) : ℝ := V * S / (α * K + S)

/-- Apparent maximum velocity of the mixed-inhibition law: its substrate
asymptote `V / β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- Apparent Michaelis constant of the mixed-inhibition law: its half-saturation
substrate concentration `α K / β`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- The apparent factor of a competitive inhibitor with concentration `I` and
dissociation constant `K_i`, `α = 1 + I/K_i`, obtained from the
rapid-equilibrium single-site binding model. -/
noncomputable def alphaOfInhibitor (I Ki : ℝ) : ℝ := 1 + I / Ki

/-- The competitive-inhibition rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def competitiveRateLaw (V K α : ℝ) : RateLaw where
  rate S := competitiveRate V K S α
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "competitive inhibition; rapid-equilibrium single-site model"
  }

/-- The mixed-inhibition rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def mixedRateLaw (V K α β : ℝ) : RateLaw where
  rate S := mixedRate V K S α β
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "mixed inhibition; rapid-equilibrium single-site model"
  }

/-! ## Rapid-equilibrium single-site competitive mechanism -/

/-- A rapid-equilibrium single-site competitive-inhibition mechanism.

Enzyme states are free enzyme `E`, enzyme–substrate complex `ES` and
enzyme–inhibitor complex `EI`; substrate and inhibitor compete for the same
binding site, so no ternary `ESI` complex is present.  `substrateBinding`
carries the binding equilibrium `E + S ⇌ ES` with `K_s = K_eq`, and
`inhibitorBinding` carries `E + I ⇌ EI` with `K_i = K_eq`; both use the
shared kernel `ChemLean.Kernel.PreEquilibriumApprox` marker.  `Vmax` is the
catalytic capacity `k_cat E_T` and `I` is the inhibitor concentration.
All sign conditions are explicit fields. -/
structure RapidEquilibrium where
  /-- Binding equilibrium `E + S ⇌ ES`; its `K_eq` is `K_s`. -/
  substrateBinding : PreEquilibriumApprox
  /-- Binding equilibrium `E + I ⇌ EI`; its `K_eq` is `K_i`. -/
  inhibitorBinding : PreEquilibriumApprox
  /-- Catalytic capacity `V_max = k_cat E_T` (mol·L⁻¹·s⁻¹). -/
  Vmax : ℝ
  /-- Explicit sign condition `0 < Vmax`. -/
  Vmax_pos : 0 < Vmax
  /-- Inhibitor concentration `I` (mol·L⁻¹). -/
  I : ℝ
  /-- Explicit sign condition `0 ≤ I`. -/
  I_nonneg : 0 ≤ I

namespace RapidEquilibrium

variable (M : RapidEquilibrium)

/-- Substrate dissociation constant `K_s` (mol·L⁻¹). -/
noncomputable def Ks : ℝ := M.substrateBinding.K_eq

/-- Inhibitor dissociation constant `K_i` (mol·L⁻¹). -/
noncomputable def Ki : ℝ := M.inhibitorBinding.K_eq

/-- The rapid-equilibrium apparent factor `α = 1 + I/K_i`. -/
noncomputable def alpha : ℝ := alphaOfInhibitor M.I M.Ki

/-- The equilibrium denominator `D(S) = 1 + S/K_s + I/K_i`; the free-enzyme
fraction is `1/D`. -/
noncomputable def D (S : ℝ) : ℝ := 1 + S / M.Ks + M.I / M.Ki

/-- Free-enzyme fraction `[E]/E_T = 1/D`. -/
noncomputable def freeFraction (S : ℝ) : ℝ := 1 / M.D S

/-- Enzyme–substrate fraction `[ES]/E_T = (S/K_s)/D`. -/
noncomputable def esFraction (S : ℝ) : ℝ := (S / M.Ks) / M.D S

/-- Enzyme–inhibitor fraction `[EI]/E_T = (I/K_i)/D`. -/
noncomputable def eiFraction (S : ℝ) : ℝ := (M.I / M.Ki) / M.D S

/-- Product-formation rate `v = V_max · [ES]/E_T`. -/
noncomputable def rate (S : ℝ) : ℝ := M.Vmax * M.esFraction S

/-- The mechanism rate packed into the shared kernel `RateLaw` interface. -/
noncomputable def rateLaw : RateLaw where
  rate S := M.rate S
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "competitive inhibition; rapid-equilibrium single-site model"
  }

end RapidEquilibrium

end COMP

/-! ### Copied from accepted module `Proofs/Basic.lean` -/

/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Basic algebraic proof module / 基础代数证明模块.

  This module contains the elementary real algebra behind the
  competitive-inhibition rate law.  Nothing here is a physical premise:
  every statement follows from the definitions in `Definitions.lean` and
  from explicit sign hypotheses on `V`, `K`, `S`, `α` (and optionally `β`).

  Main ingredients / 主要构件:
  * `mixedRate_eq_mmRate` — the mixed-inhibition law is the
    Michaelis–Menten law with apparent parameters `V/β` and `αK/β`;
  * `competitiveRate_eq_mixedRate` and `competitiveRate_eq_mmRate` — the
    `β = 1` specialization and its Michaelis–Menten reparameterization;
  * `competitiveRate_tendsto` — the substrate asymptote `V`;
  * `competitiveRate_half_iff` — half-saturation exactly at the apparent
    Michaelis constant `αK`;
  * `competitiveRate_lt_maxVelocity` — the rate stays strictly below `V`
    for finite positive substrate;
  * `competitiveRate_strictMonoOn` — strict monotonicity in `S`;
  * `competitiveRate_strictAnti_alpha` — increasing `α` lowers the rate at
    fixed substrate concentration;
  * kernel `RateLaw` projection lemmas.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace COMP

/-! ## Kernel-interface projections -/

/-- The competitive rate law packaged through `ChemLean.Kernel.RateLaw`
evaluates to `competitiveRate`. -/
theorem competitiveRateLaw_rate (V K α : ℝ) (S : ℝ) :
    (competitiveRateLaw V K α).rate S = competitiveRate V K S α := rfl

/-- The mixed rate law packaged through `ChemLean.Kernel.RateLaw` evaluates
to `mixedRate`. -/
theorem mixedRateLaw_rate (V K α β : ℝ) (S : ℝ) :
    (mixedRateLaw V K α β).rate S = mixedRate V K S α β := rfl

/-! ## Apparent-parameter reparametrization of the mixed law -/

/-- The general mixed-inhibition law is the Michaelis–Menten law with apparent
maximum velocity `V/β` and apparent Michaelis constant `αK/β`. -/
theorem mixedRate_eq_mmRate (V K S α β : ℝ) (hβ : β ≠ 0) :
    mixedRate V K S α β = mmRate (apparentVmax V β) (apparentKm K α β) S := by
  have hsub : α * K / β + S = (α * K + β * S) / β := by
    field_simp
  by_cases hd : α * K + β * S = 0
  · unfold mixedRate mmRate apparentVmax apparentKm
    rw [hsub, hd, zero_div, div_zero, div_zero]
  · have hden' : α * K / β + S ≠ 0 := by
      rw [hsub]
      exact div_ne_zero hd hβ
    unfold mixedRate mmRate apparentVmax apparentKm
    field_simp

/-- For `β = 1` the apparent maximum velocity is the original `V`. -/
theorem apparentVmax_one (V : ℝ) : apparentVmax V 1 = V := by
  unfold apparentVmax
  ring

/-- For `β = 1` the apparent Michaelis constant is `α K`. -/
theorem apparentKm_one (K α : ℝ) : apparentKm K α 1 = α * K := by
  unfold apparentKm
  ring

/-- The competitive-inhibition rate is the mixed-inhibition law at `β = 1`. -/
theorem competitiveRate_eq_mixedRate (V K S α : ℝ) :
    competitiveRate V K S α = mixedRate V K S α 1 := by
  unfold competitiveRate mixedRate
  ring

/-- The competitive-inhibition rate is the Michaelis–Menten law with apparent
maximum velocity `V` and apparent Michaelis constant `α K`. -/
theorem competitiveRate_eq_mmRate (V K S α : ℝ) :
    competitiveRate V K S α = mmRate (apparentVmax V 1) (apparentKm K α 1) S := by
  rw [competitiveRate_eq_mixedRate]
  exact mixedRate_eq_mmRate V K S α 1 one_ne_zero

/-- The competitive-inhibition rate at `α = 1` is the uninhibited
Michaelis–Menten rate with the same `V` and `K`. -/
theorem competitiveRate_one_eq_mmRate (V K S : ℝ) :
    competitiveRate V K S 1 = mmRate V K S := by
  unfold competitiveRate mmRate
  ring

/-! ## Michaelis–Menten semantics of the apparent parameters -/

/-- At a substrate concentration equal to the Michaelis-constant parameter, the
Michaelis–Menten rate is exactly half the maximum-velocity parameter. -/
theorem mmRate_half {V K : ℝ} (hK : K ≠ 0) : mmRate V K K = V / 2 := by
  have hKK : K + K ≠ 0 := by
    have h2 : K + K = 2 * K := by ring
    rw [h2]
    exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hK
  unfold mmRate
  field_simp
  ring

/-- The maximum-velocity parameter of the Michaelis–Menten law is its substrate
asymptote: `mmRate V K S → V` as `S → ∞`, for any `K`. -/
theorem mmRate_tendsto (V K : ℝ) :
    Filter.Tendsto (fun S => mmRate V K S) Filter.atTop (nhds V) := by
  have hkey : ∀ S : ℝ, S ≠ 0 → K + S ≠ 0 → mmRate V K S = V / (1 + K * S⁻¹) := by
    intro S hS hKS
    have hEq : (1 : ℝ) + K * S⁻¹ = (K + S) * S⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hS]
      ring
    unfold mmRate
    rw [hEq, div_eq_inv_mul, div_eq_inv_mul, mul_inv, inv_inv]
    ring
  have hinv : Filter.Tendsto (fun S : ℝ => S⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun S : ℝ => K * S⁻¹) Filter.atTop (nhds (K * 0)) :=
    Filter.Tendsto.const_mul K hinv
  have h2 : Filter.Tendsto (fun S : ℝ => 1 + K * S⁻¹) Filter.atTop (nhds (1 : ℝ)) := by
    simpa using (Filter.Tendsto.add (tendsto_const_nhds (x := (1 : ℝ))) h1)
  have h3 : Filter.Tendsto (fun S : ℝ => V / (1 + K * S⁻¹)) Filter.atTop (nhds (V / 1)) :=
    Filter.Tendsto.div (tendsto_const_nhds (x := V)) h2 one_ne_zero
  rw [show (V / 1 : ℝ) = V from div_one V] at h3
  have hev : (fun S : ℝ => V / (1 + K * S⁻¹)) =ᶠ[Filter.atTop]
      (fun S => mmRate V K S) := by
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ), Filter.eventually_gt_atTop (-K)] with S hSne hSgt
    have hKSpos : 0 < K + S := by linarith
    exact (hkey S hSne (ne_of_gt hKSpos)).symm
  exact Filter.Tendsto.congr' hev h3

/-- The apparent maximum velocity of the mixed law is its substrate asymptote:
`mixedRate V K S α β → V/β` as `S → ∞` (for `β ≠ 0`). -/
theorem mixedRate_tendsto (V K α β : ℝ) (hβ : β ≠ 0) :
    Filter.Tendsto (fun S => mixedRate V K S α β) Filter.atTop
      (nhds (apparentVmax V β)) := by
  have hfun : (fun S => mixedRate V K S α β) =
      (fun S => mmRate (apparentVmax V β) (apparentKm K α β) S) :=
    funext fun S => mixedRate_eq_mmRate V K S α β hβ
  rw [hfun]
  exact mmRate_tendsto _ _

/-- The competitive-inhibition rate tends to `V` as the substrate
concentration tends to infinity: the maximum velocity is unchanged by the
competitive inhibitor. -/
theorem competitiveRate_tendsto (V K α : ℝ) :
    Filter.Tendsto (fun S => competitiveRate V K S α) Filter.atTop (nhds V) := by
  have hfun : (fun S => competitiveRate V K S α) =
      (fun S => mmRate (apparentVmax V 1) (apparentKm K α 1) S) :=
    funext fun S => competitiveRate_eq_mmRate V K S α
  rw [hfun]
  simpa [apparentVmax] using
    (mmRate_tendsto (apparentVmax V 1) (apparentKm K α 1))

/-- Half-saturation for the competitive-inhibition law: at substrate
concentration equal to the apparent Michaelis constant `α K`, the rate is
exactly half of the maximum velocity `V`. -/
theorem competitiveRate_half {V K α : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) :
    competitiveRate V K (apparentKm K α 1) α = V / 2 := by
  have hAK : apparentKm K α 1 ≠ 0 := by
    unfold apparentKm
    exact div_ne_zero (mul_ne_zero hα hK) one_ne_zero
  rw [competitiveRate_eq_mmRate V K (apparentKm K α 1) α]
  rw [apparentVmax_one]
  exact mmRate_half hAK

/-- The apparent Michaelis constant is exactly the substrate concentration at
which the competitive-inhibition rate is half-maximal. -/
theorem competitiveRate_half_iff {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) (hS : 0 ≤ S) :
    competitiveRate V K S α = V / 2 ↔ S = apparentKm K α 1 := by
  have hd : 0 < α * K + S := add_pos_of_pos_of_nonneg (mul_pos hα hK) hS
  constructor
  · intro h
    have h' : V * S = (V / 2) * (α * K + S) := by
      unfold competitiveRate at h
      exact (div_eq_iff (ne_of_gt hd)).mp h
    have h2 : V * S = V * (α * K) := by
      nlinarith
    have h3 : S = α * K := mul_left_cancel₀ (ne_of_gt hV) h2
    simpa [apparentKm] using h3
  · intro h
    rw [h]
    unfold apparentKm
    rw [div_one]
    unfold competitiveRate
    have hAK : 0 < α * K := mul_pos hα hK
    have hden : α * K + α * K ≠ 0 := ne_of_gt (by linarith)
    field_simp [hden]
    ring

/-! ## Positivity, upper bound and monotonicity -/

/-- The competitive-inhibition rate is strictly positive under the card's
positivity regime. -/
theorem competitiveRate_pos {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    0 < competitiveRate V K S α := by
  unfold competitiveRate
  exact div_pos (mul_pos hV hS) (add_pos (mul_pos hα hK) hS)

/-- At zero substrate the competitive-inhibition rate vanishes. -/
theorem competitiveRate_zero (V K α : ℝ) : competitiveRate V K 0 α = 0 := by
  unfold competitiveRate
  simp

/-- The competitive-inhibition rate stays strictly below the maximum velocity
`V` at every finite positive substrate concentration. -/
theorem competitiveRate_lt_maxVelocity {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    competitiveRate V K S α < V := by
  have hden : 0 < α * K + S := add_pos (mul_pos hα hK) hS
  unfold competitiveRate
  rw [div_lt_iff₀ hden]
  nlinarith [mul_pos hV (mul_pos hα hK)]

/-- The apparent maximum velocity of the mixed law is the original `V` when
`β = 1`. -/
theorem apparentVmax_one_pos {V : ℝ} (hV : 0 < V) : 0 < apparentVmax V 1 := by
  simpa [apparentVmax] using hV

/-- The apparent Michaelis constant `α K` is strictly positive under the
card's positivity regime. -/
theorem apparentKm_pos {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    0 < apparentKm K α 1 := by
  unfold apparentKm
  simpa using mul_pos hα hK

/-- The apparent Michaelis constant is strictly increasing in the inhibition
factor `α` at fixed positive `K`. -/
theorem apparentKm_strictMono_alpha {K α₁ α₂ : ℝ}
    (hK : 0 < K) (_hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    apparentKm K α₁ 1 < apparentKm K α₂ 1 := by
  unfold apparentKm
  rw [div_one, div_one]
  exact mul_lt_mul_of_pos_right hα₁₂ hK

/-- An inhibition factor `α ≥ 1` does not decrease the apparent Michaelis
constant relative to `K`. -/
theorem apparentKm_ge_of_one_le {K α : ℝ} (hK : 0 < K) (hα : 1 ≤ α) :
    K ≤ apparentKm K α 1 := by
  unfold apparentKm
  rw [div_one]
  nlinarith

/-- The difference formula for the competitive-inhibition rate in the
substrate concentration. -/
theorem competitiveRate_sub (V K b a α : ℝ)
    (hb : α * K + b ≠ 0) (ha : α * K + a ≠ 0) :
    competitiveRate V K b α - competitiveRate V K a α
      = V * (α * K) * (b - a) / ((α * K + b) * (α * K + a)) := by
  unfold competitiveRate
  field_simp [hb, ha]
  ring

/-- The competitive-inhibition rate is strictly increasing in the substrate
concentration on the physically admissible domain `S ≥ 0`. -/
theorem competitiveRate_strictMonoOn {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    StrictMonoOn (fun S : ℝ => competitiveRate V K S α) (Set.Ici 0) := by
  intro a ha b hb hab
  have hda : 0 < α * K + a := add_pos_of_pos_of_nonneg (mul_pos hα hK) ha
  have hdb : 0 < α * K + b := add_pos_of_pos_of_nonneg (mul_pos hα hK) (le_trans ha (le_of_lt hab))
  have hdiff := competitiveRate_sub V K b a α (ne_of_gt hdb) (ne_of_gt hda)
  have hnum : 0 < V * (α * K) * (b - a) :=
    mul_pos (mul_pos hV (mul_pos hα hK)) (sub_pos.mpr hab)
  have hden : 0 < (α * K + b) * (α * K + a) := mul_pos hdb hda
  have hpos : 0 < competitiveRate V K b α - competitiveRate V K a α := by
    rw [hdiff]
    exact div_pos hnum hden
  exact sub_pos.mp hpos

/-- At fixed positive substrate concentration, increasing the inhibition
factor `α` strictly lowers the competitive-inhibition rate. -/
theorem competitiveRate_strictAnti_alpha {V K S α₁ α₂ : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    competitiveRate V K S α₂ < competitiveRate V K S α₁ := by
  have hα₂ : 0 < α₂ := lt_trans hα₁ hα₁₂
  have hd₁ : 0 < α₁ * K + S := add_pos (mul_pos hα₁ hK) hS
  have hd₂ : 0 < α₂ * K + S := add_pos (mul_pos hα₂ hK) hS
  unfold competitiveRate
  rw [div_lt_div_iff₀ hd₂ hd₁]
  have hVS : 0 < V * S := mul_pos hV hS
  nlinarith [mul_pos hVS (mul_pos (sub_pos.mpr hα₁₂) hK)]

/-- An inhibitor with `α > 1` strictly lowers the rate relative to the
uninhibited `α = 1` law at fixed positive substrate. -/
theorem competitiveRate_lt_uninhibited {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    competitiveRate V K S α < competitiveRate V K S 1 :=
  competitiveRate_strictAnti_alpha hV hK hS zero_lt_one hα

end COMP

/-! ### Copied from accepted module `Proofs/Mechanism.lean` -/

/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Rapid-equilibrium mechanism proof module / 快速平衡机制证明模块.

  This module derives the competitive-inhibition rate law from the declared
  rapid-equilibrium single-site mechanism:

  * `E + S ⇌ ES` with dissociation constant `K_s` (kernel
    `PreEquilibriumApprox` carried by `substrateBinding`);
  * `E + I ⇌ EI` with dissociation constant `K_i` (kernel
    `PreEquilibriumApprox` carried by `inhibitorBinding`);
  * the inhibitor competes with the substrate for the same free enzyme, so
    no ternary `ESI` complex appears;
  * enzyme conservation normalizes the three fractions to one;
  * the product-formation rate is `v = V_max · [ES]/E_T`.

  The resulting rate is exactly the card's law with `α = 1 + I/K_i`:
  `v = V_max S/(α K_s + S)`.  In particular the inhibitor raises the apparent
  Michaelis constant `K_s(1 + I/K_i)` while leaving the substrate asymptote
  `V_max` unchanged.

  Every modelling assumption is an explicit field of `RapidEquilibrium` or an
  explicit hypothesis of the theorem; nothing is hidden in a typeclass.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace COMP

namespace RapidEquilibrium

variable (M : RapidEquilibrium)

/-! ## Positivity of the derived parameters -/

/-- The substrate dissociation constant `K_s` is positive. -/
theorem Ks_pos : 0 < M.Ks :=
  M.substrateBinding.K_eq_pos

/-- The inhibitor dissociation constant `K_i` is positive. -/
theorem Ki_pos : 0 < M.Ki :=
  M.inhibitorBinding.K_eq_pos

/-- The rapid-equilibrium apparent factor `α = 1 + I/K_i` is positive. -/
theorem alpha_pos : 0 < M.alpha := by
  unfold alpha alphaOfInhibitor
  have hI : 0 ≤ M.I / M.Ki := div_nonneg M.I_nonneg (le_of_lt M.Ki_pos)
  linarith

/-- For a positive inhibitor concentration the apparent factor `α` is
strictly greater than one. -/
theorem one_lt_alpha (hI : 0 < M.I) : 1 < M.alpha := by
  unfold alpha alphaOfInhibitor
  have hI' : 0 < M.I / M.Ki := div_pos hI M.Ki_pos
  linarith

/-- The equilibrium denominator `D(S)` is positive for nonnegative substrate
concentration. -/
theorem D_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.D S := by
  unfold D
  have h1 : 0 ≤ S / M.Ks := div_nonneg hS (le_of_lt M.Ks_pos)
  have h2 : 0 ≤ M.I / M.Ki := div_nonneg M.I_nonneg (le_of_lt M.Ki_pos)
  linarith

/-! ## Enzyme conservation in fractions -/

/-- The free-enzyme, ES and EI fractions sum to one: the single-site
competitive mechanism conserves total enzyme. -/
theorem fraction_sum {S : ℝ} (hS : 0 ≤ S) :
    M.freeFraction S + M.esFraction S + M.eiFraction S = 1 := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  unfold freeFraction esFraction eiFraction
  rw [← add_div, ← add_div]
  rw [show 1 + S / M.Ks + M.I / M.Ki = M.D S from rfl]
  exact div_self hD

/-! ## The mechanism rate is the competitive-inhibition rate law -/

/-- The rapid-equilibrium product-formation rate is exactly the
competitive-inhibition law with `α = 1 + I/K_i`. -/
theorem rate_eq_competitiveRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = competitiveRate M.Vmax M.Ks S M.alpha := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  have hden : M.alpha * M.Ks + S ≠ 0 := by
    have h : 0 < M.alpha * M.Ks + S :=
      add_pos_of_pos_of_nonneg (mul_pos M.alpha_pos M.Ks_pos) hS
    exact ne_of_gt h
  unfold rate esFraction D alpha alphaOfInhibitor competitiveRate
  field_simp [ne_of_gt M.Ks_pos, ne_of_gt M.Ki_pos, hD, hden]
  ring

/-- The rapid-equilibrium mechanism rate is the mixed-inhibition law at
`β = 1`. -/
theorem rate_eq_mixedRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = mixedRate M.Vmax M.Ks S M.alpha 1 := by
  rw [M.rate_eq_competitiveRate S hS, competitiveRate_eq_mixedRate]

/-- The mechanism rate is the Michaelis–Menten law with apparent maximum
velocity `V_max` and apparent Michaelis constant `α K_s`. -/
theorem rate_eq_mmRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = mmRate (apparentVmax M.Vmax 1) (apparentKm M.Ks M.alpha 1) S := by
  rw [M.rate_eq_competitiveRate S hS, competitiveRate_eq_mmRate]

/-- The mechanism apparent Michaelis constant is `K_s (1 + I/K_i)`. -/
theorem apparentKm_eq :
    apparentKm M.Ks M.alpha 1 = M.Ks * (1 + M.I / M.Ki) := by
  unfold apparentKm alpha alphaOfInhibitor
  rw [div_one]
  ring

/-- A positive inhibitor concentration strictly raises the apparent
Michaelis constant above the uninhibited `K_s`. -/
theorem apparentKm_gt_Ks (hI : 0 < M.I) :
    M.Ks < apparentKm M.Ks M.alpha 1 := by
  unfold apparentKm
  rw [div_one]
  exact lt_mul_of_one_lt_left M.Ks_pos (M.one_lt_alpha hI)

/-! ## Range, monotonicity and asymptote -/

/-- The mechanism rate is strictly positive for positive substrate
concentration. -/
theorem rate_pos {S : ℝ} (hS : 0 < S) : 0 < M.rate S :=
  by
    rw [M.rate_eq_competitiveRate S (le_of_lt hS)]
    exact competitiveRate_pos M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate stays strictly below `V_max` at finite positive
substrate concentration. -/
theorem rate_lt_Vmax {S : ℝ} (hS : 0 < S) : M.rate S < M.Vmax := by
  rw [M.rate_eq_competitiveRate S (le_of_lt hS)]
  exact competitiveRate_lt_maxVelocity M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate tends to the same maximum velocity `V_max` as
`S → ∞`, independently of the inhibitor concentration. -/
theorem rate_tendsto :
    Filter.Tendsto (fun S => M.rate S) Filter.atTop (nhds M.Vmax) := by
  have hev : (fun S => M.rate S) =ᶠ[Filter.atTop]
      (fun S => competitiveRate M.Vmax M.Ks S M.alpha) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    exact M.rate_eq_competitiveRate S hS
  exact Filter.Tendsto.congr' hev.symm (competitiveRate_tendsto M.Vmax M.Ks M.alpha)

/-- With a positive inhibitor concentration the mechanism rate is strictly
below the uninhibited Michaelis–Menten rate at the same substrate
concentration. -/
theorem rate_lt_uninhibited {S : ℝ} (hS : 0 < S) (hI : 0 < M.I) :
    M.rate S < mmRate M.Vmax M.Ks S := by
  rw [M.rate_eq_competitiveRate S (le_of_lt hS), ← competitiveRate_one_eq_mmRate]
  exact competitiveRate_strictAnti_alpha M.Vmax_pos M.Ks_pos hS zero_lt_one
    (M.one_lt_alpha hI)

/-! ## Kernel-interface projection -/

/-- The mechanism rate law packaged through `ChemLean.Kernel.RateLaw`
evaluates to `M.rate`. -/
theorem rateLaw_rate (S : ℝ) : M.rateLaw.rate S = M.rate S := rfl

end RapidEquilibrium

end COMP

/-! ### Copied from accepted module `Proofs/Examples.lean` -/

/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Concrete witnesses / 具体见证.

  This module provides non-triviality checks: concrete numeric instances of
  the competitive-inhibition law, the `β = 1` mixed-law specialization, the
  apparent parameters, half-saturation, the strict upper bound `V`, the
  lowering of the rate by an inhibitor, and a fully instantiated
  rapid-equilibrium mechanism.

  The example mechanism uses `V_max = 12`, substrate binding
  `k_forward = 1`, `k_reverse = 1/2` (so `K_s = 2`), inhibitor binding
  `k_forward = 1`, `k_reverse = 1/4` (so `K_i = 4`), and inhibitor
  concentration `I = 12`, giving `α = 4`.  At `S = 6` the rate is
  `12·6/(4·2 + 6) = 36/7`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace COMP

open ChemLean.Kernel

namespace Examples

/-! ## Numeric witnesses for the card's rate law -/

/-- The competitive rate at `V = 12, K = 2, S = 6, α = 4` is `36/7`. -/
theorem competitive_concrete :
    competitiveRate 12 2 6 4 = 36 / 7 := by
  norm_num [competitiveRate]

/-- The mixed-inhibition law at `β = 1` agrees with the competitive rate on
the same instance. -/
theorem mixed_beta_one_concrete :
    mixedRate 12 2 6 4 1 = 36 / 7 := by
  norm_num [mixedRate]

/-- The apparent Michaelis constant at `K = 2, α = 4, β = 1` is `8`. -/
theorem apparentKm_concrete : apparentKm 2 4 1 = 8 := by
  norm_num [apparentKm]

/-- The apparent maximum velocity at `V = 12, β = 1` is the original `12`. -/
theorem apparentVmax_concrete : apparentVmax 12 1 = 12 := by
  norm_num [apparentVmax]

/-- Half-saturation: at `S = α K = 8` the rate is exactly `V/2 = 6`. -/
theorem half_saturation_concrete :
    competitiveRate 12 2 8 4 = 6 := by
  norm_num [competitiveRate]

/-- The rate stays strictly below the maximum velocity on the concrete
instance. -/
theorem rate_lt_max_concrete : competitiveRate 12 2 6 4 < 12 := by
  norm_num [competitiveRate]

/-- An inhibitor with `α = 4` lowers the rate relative to the uninhibited
`α = 1` law on the concrete instance. -/
theorem inhibited_lt_uninhibited_concrete :
    competitiveRate 12 2 6 4 < competitiveRate 12 2 6 1 := by
  norm_num [competitiveRate]

/-! ## A fully instantiated rapid-equilibrium mechanism -/

/-- Substrate binding equilibrium with `k_forward = 1` and
`k_reverse = 1/2`, so `K_s = 2`. -/
noncomputable def exampleSubstrateBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 2
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- Inhibitor binding equilibrium with `k_forward = 1` and
`k_reverse = 1/4`, so `K_i = 4`. -/
noncomputable def exampleInhibitorBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 4
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- The example competitive-inhibition mechanism: `V_max = 12`,
`I = 12`, `K_s = 2`, `K_i = 4`, hence `α = 4`. -/
noncomputable def exampleMechanism : RapidEquilibrium where
  substrateBinding := exampleSubstrateBinding
  inhibitorBinding := exampleInhibitorBinding
  Vmax := 12
  Vmax_pos := by norm_num
  I := 12
  I_nonneg := by norm_num

/-- The example substrate constant is `K_s = 2`. -/
theorem exampleMechanism_Ks : exampleMechanism.Ks = 2 := by
  unfold RapidEquilibrium.Ks exampleMechanism exampleSubstrateBinding
  norm_num [PreEquilibriumApprox.K_eq]

/-- The example inhibitor constant is `K_i = 4`. -/
theorem exampleMechanism_Ki : exampleMechanism.Ki = 4 := by
  unfold RapidEquilibrium.Ki exampleMechanism exampleInhibitorBinding
  norm_num [PreEquilibriumApprox.K_eq]

/-- The example apparent factor is `α = 1 + 12/4 = 4`. -/
theorem exampleMechanism_alpha : exampleMechanism.alpha = 4 := by
  unfold RapidEquilibrium.alpha alphaOfInhibitor
  rw [exampleMechanism_Ki]
  norm_num [exampleMechanism]

/-- The example mechanism rate at `S = 6` is `36/7`. -/
theorem exampleMechanism_rate_six : exampleMechanism.rate 6 = 36 / 7 := by
  have h := exampleMechanism.rate_eq_competitiveRate 6 (by norm_num : (0 : ℝ) ≤ 6)
  rw [h]
  rw [show exampleMechanism.Vmax = 12 from rfl, exampleMechanism_Ks, exampleMechanism_alpha]
  norm_num [competitiveRate]

/-- The example mechanism conserves enzyme in fractions. -/
theorem exampleMechanism_fraction_sum :
    exampleMechanism.freeFraction 6 + exampleMechanism.esFraction 6 +
      exampleMechanism.eiFraction 6 = 1 := by
  have h := exampleMechanism.fraction_sum (S := 6) (by norm_num : (0 : ℝ) ≤ 6)
  simpa using h

/-- The example mechanism rate is strictly below `V_max`. -/
theorem exampleMechanism_rate_lt_Vmax : exampleMechanism.rate 6 < 12 := by
  have h := exampleMechanism.rate_lt_Vmax (S := 6) (by norm_num : (0 : ℝ) < 6)
  simpa [exampleMechanism, exampleMechanism_Ks] using h

/-- The example inhibitor strictly raises the apparent Michaelis constant
above `K_s = 2`. -/
theorem exampleMechanism_apparentKm_gt :
    (2 : ℝ) < apparentKm 2 4 1 := by
  norm_num [apparentKm]

/-- The example mechanism rate is strictly below the uninhibited
Michaelis–Menten rate at `S = 6`. -/
theorem exampleMechanism_rate_lt_uninhibited :
    exampleMechanism.rate 6 < mmRate 12 2 6 := by
  have h := exampleMechanism.rate_lt_uninhibited (S := 6)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 12)
  rw [exampleMechanism_Ks] at h
  exact h

end Examples

end COMP

/-! ### Copied from accepted module `Statements.lean` -/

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