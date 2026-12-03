/-
  Proofs/RightInterface.lean — source-annotated interface copy of TH-000022
  "Uncompetitive Inhibition" (反竞争性抑制), version 3.

  Source: theories/TH-000022/v3/submissions/sub_5c990ad6b6982b11acbf88e9
  Repo commit: 0f85a337a7dc1efae03866b6f4c92e4216b39430
  Accepted module: Theory (namespace UNCOMP)
  Kernel release: kernel-1.0.0; toolchain leanprover/lean4:v4.36.0.

  The declarations, signatures and proof texts below are copied verbatim from
  the accepted artifact's Definitions.lean, Proofs/Basic.lean,
  Proofs/Mechanism.lean, Proofs/Examples.lean, Proofs.lean, Statements.lean and
  Theory.lean.  Only the local module imports are removed and replaced by the
  kernel import plus the same minimal Mathlib modules the accepted Basic module
  already imported.  No declaration is renamed, weakened or strengthened.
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



/- ===== source module: Definitions.lean ===== -/

/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，反竞争性抑制速率为 v=VS/(K+αS)，由混合抑制速率律
  取 α=1 得到。表观最大速率 V/α 与表观 Michaelis 常数 K/α 都按同一因子 α
  降低。该结论假设快速平衡单位点模型和理想反竞争行为，不覆盖部分抑制机制。

  Theory Card (statement_en):
  For positive V, K, S, and α, the uncompetitive rate is v=V S/(K+α S),
  obtained from the mixed-inhibition law with α=1. Both the apparent maximum
  velocity V/α and the apparent Michaelis constant K/α are reduced by the same
  factor α. The statement assumes the rapid-equilibrium single-site model and
  ideal uncompetitive behavior; it does not cover partial mechanisms.

  What this module fixes / 本模块固定的对象:
  * `mmRate` — the Michaelis–Menten saturation form `V S/(K + S)`.
  * `mixedRate` — the mixed-inhibition rate law `V S/(α K + β S)`, where the
    first factor `α` weights the free-enzyme pathway and the second factor `β`
    weights the ES-complex pathway.
  * `uncompetitiveRate` — the card's uncompetitive rate `V S/(K + α S)`, i.e.
    the mixed-inhibition law at free-enzyme factor `1` and ES factor `α`.
  * `apparentVmax` — the apparent maximum velocity `V/β` of the mixed law.
  * `apparentKm` — the apparent Michaelis constant `α K/β` of the mixed law.
    For the uncompetitive specialization this becomes `K/α`.
  * `uncompetitiveRateLaw` and `mixedRateLaw` — the same rate laws packed into
    the shared kernel `ChemLean.Kernel.RateLaw` interface.
  * `RapidEquilibrium` — a rapid-equilibrium single-site uncompetitive
    mechanism: substrate binds free enzyme (`E + S ⇌ ES`), the inhibitor
    binds only the enzyme–substrate complex (`ES + I ⇌ ESI`), the enzyme is
    conserved, and the product-formation rate is the catalytic capacity times
    the ES fraction.  Its binding equilibria are carried by the shared kernel
    `ChemLean.Kernel.PreEquilibriumApprox`.
  * `RapidEquilibrium.Ks`, `.Ki`, `.alpha`, `.D`, `.freeFraction`,
    `.esFraction`, `.esiFraction`, `.rate`, `.rateLaw` — the derived binding
    constants, uncompetitive factor, equilibrium denominator, enzyme fractions
    and product-formation rate.

  Units / 单位: `V`, `Vmax` in mol/(L·s); `K`, `K_s`, `K_i`, `S`, `I` in
  mol/L; `α`, `β` dimensionless.  All quantities are bare reals in one coherent
  molar unit system; Lean performs no unit conversion.  The rate is the
  extent-based product-formation rate of the shared kernel convention.

  Scope / 范围: the algebraic definitions introduce no physical premise beyond
  the card's declared parameters.  The mechanism structure carries every
  modelling assumption as an explicit field or hypothesis.  Partial
  mechanisms, cooperative kinetics and allosteric kinetics are not
  represented.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.
-/

namespace UNCOMP

open ChemLean.Kernel

/-! ## Michaelis–Menten and inhibition rate forms -/

/-- Michaelis–Menten saturation rate `v = V · S / (K + S)` with maximum-velocity
parameter `V` and Michaelis-constant parameter `K`. -/
noncomputable def mmRate (V K S : ℝ) : ℝ := V * S / (K + S)

/-- Mixed-inhibition rate law `v = V · S / (α K + β S)`: the factor `α` weights
the free-enzyme substrate-affinity pathway and `β` the ES-complex pathway.
The uncompetitive case has free-enzyme factor `1` and ES factor `α`. -/
noncomputable def mixedRate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- Uncompetitive-inhibition rate law `v = V · S / (K + α S)`: the
mixed-inhibition law at free-enzyme factor `1` and ES factor `α`. -/
noncomputable def uncompetitiveRate (V K S α : ℝ) : ℝ :=
  V * S / (K + α * S)

/-- Apparent maximum velocity of the mixed-inhibition law: its substrate
asymptote `V / β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- Apparent Michaelis constant of the mixed-inhibition law: its half-saturation
substrate concentration `α K / β`.  For the uncompetitive specialization
(`α = 1`, `β = α`) this is `K / α`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- The uncompetitive rate packed into the shared kernel `RateLaw` interface,
as a scalar rate law in the substrate concentration `S`. -/
noncomputable def uncompetitiveRateLaw (V K α : ℝ) : RateLaw where
  rate S := uncompetitiveRate V K S α
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "uncompetitive inhibition; rapid-equilibrium single-site model"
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

/-! ## Rapid-equilibrium single-site uncompetitive mechanism -/

/-- A rapid-equilibrium single-site uncompetitive-inhibition mechanism.

Enzyme states are free enzyme `E`, enzyme–substrate complex `ES` and the
ternary enzyme–substrate–inhibitor complex `ESI`.  The inhibitor binds only
the ES complex, so `substrateBinding` carries `E + S ⇌ ES` with
`K_s = K_eq`, while `inhibitorBinding` carries `ES + I ⇌ ESI` with
`K_i = K_eq`; both use the shared kernel
`ChemLean.Kernel.PreEquilibriumApprox` marker.  `Vmax` is the catalytic
capacity `k_cat E_T` and `I` is the inhibitor concentration.  All sign
conditions are explicit fields. -/
structure RapidEquilibrium where
  /-- Binding equilibrium `E + S ⇌ ES`; its `K_eq` is `K_s`. -/
  substrateBinding : PreEquilibriumApprox
  /-- Binding equilibrium `ES + I ⇌ ESI`; its `K_eq` is `K_i`. -/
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

/-- Inhibitor dissociation constant `K_i` (mol·L⁻¹), for binding to `ES`. -/
noncomputable def Ki : ℝ := M.inhibitorBinding.K_eq

/-- The rapid-equilibrium uncompetitive factor `α = 1 + I/K_i`. -/
noncomputable def alpha : ℝ := 1 + M.I / M.Ki

/-- The equilibrium denominator `D(S) = K_s + S + S·(I/K_i)`, proportional to
the total-enzyme normalization at substrate concentration `S`. -/
noncomputable def D (S : ℝ) : ℝ := M.Ks + S + S * (M.I / M.Ki)

/-- Free-enzyme fraction `[E]/E_T = K_s / D(S)`. -/
noncomputable def freeFraction (S : ℝ) : ℝ := M.Ks / M.D S

/-- Enzyme–substrate fraction `[ES]/E_T = S / D(S)`. -/
noncomputable def esFraction (S : ℝ) : ℝ := S / M.D S

/-- Enzyme–substrate–inhibitor fraction
`[ESI]/E_T = S·(I/K_i) / D(S)`. -/
noncomputable def esiFraction (S : ℝ) : ℝ :=
  (S * (M.I / M.Ki)) / M.D S

/-- Product-formation rate `v = V_max · [ES]/E_T`. -/
noncomputable def rate (S : ℝ) : ℝ := M.Vmax * M.esFraction S

/-- The mechanism rate packed into the shared kernel `RateLaw` interface. -/
noncomputable def rateLaw : RateLaw where
  rate S := M.rate S
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "uncompetitive inhibition; rapid-equilibrium single-site model"
  }

end RapidEquilibrium

end UNCOMP

/- ===== source module: Proofs/Basic.lean ===== -/

/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Basic algebraic proof module / 基础代数证明模块.

  This module contains the elementary real algebra behind the
  uncompetitive-inhibition rate law.  Nothing here is a physical premise:
  every statement follows from the definitions in `Definitions.lean` and
  from explicit sign hypotheses on `V`, `K`, `S`, `α`.

  Main ingredients / 主要构件:
  * `mixedRate_eq_mmRate` — the mixed-inhibition law is the
    Michaelis–Menten law with apparent parameters `V/β` and `αK/β`;
  * `uncompetitiveRate_eq_mixedRate` — the card's rate is the mixed law at
    free-enzyme factor `1` and ES factor `α`;
  * `uncompetitiveRate_eq_mmRate` — the card's rate is the Michaelis–Menten
    law with apparent parameters `V/α` and `K/α`;
  * `uncompetitiveRate_tendsto` — the substrate asymptote `V/α`;
  * `uncompetitiveRate_half_iff` — half-saturation exactly at `K/α`;
  * `uncompetitiveRate_lt_apparentVmax` — the rate stays strictly below the
    apparent maximum velocity for finite positive substrate;
  * `uncompetitiveRate_strictMonoOn` — strict monotonicity in `S`;
  * `uncompetitiveRate_strictAnti_alpha` — increasing `α` lowers the rate at
    fixed substrate concentration;
  * apparent-parameter scaling by the same factor `α`;
  * kernel `RateLaw` projection lemmas.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace UNCOMP

/-! ## Kernel-interface projections -/

/-- The uncompetitive rate law packaged through `ChemLean.Kernel.RateLaw`
evaluates to `uncompetitiveRate`. -/
theorem uncompetitiveRateLaw_rate (V K α : ℝ) (S : ℝ) :
    (uncompetitiveRateLaw V K α).rate S = uncompetitiveRate V K S α := rfl

/-- The mixed rate law packaged through `ChemLean.Kernel.RateLaw` evaluates
to `mixedRate`. -/
theorem mixedRateLaw_rate (V K α β : ℝ) (S : ℝ) :
    (mixedRateLaw V K α β).rate S = mixedRate V K S α β := rfl

/-! ## Apparent-parameter reparametrization -/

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

/-- The apparent maximum velocity `V/β` is exactly `V` divided by the ES
factor `β`. -/
theorem apparentVmax_eq (V β : ℝ) : apparentVmax V β = V / β := rfl

/-- For the uncompetitive specialization (`α = 1`, `β = α`) the apparent
Michaelis constant is exactly `K / α`. -/
theorem apparentKm_eq (K α : ℝ) : apparentKm K 1 α = K / α := by
  unfold apparentKm
  ring

/-- The uncompetitive rate is the mixed-inhibition law with free-enzyme factor
`1` and ES factor `α`. -/
theorem uncompetitiveRate_eq_mixedRate (V K S α : ℝ) :
    uncompetitiveRate V K S α = mixedRate V K S 1 α := by
  unfold uncompetitiveRate mixedRate
  ring

/-- The uncompetitive rate is the card's explicit formula
`V * S / (K + α * S)`. -/
theorem uncompetitiveRate_eq_form (V K S α : ℝ) :
    uncompetitiveRate V K S α = V * S / (K + α * S) := rfl

/-- The uncompetitive rate is the Michaelis–Menten law with apparent maximum
velocity `V/α` and apparent Michaelis constant `K/α`. -/
theorem uncompetitiveRate_eq_mmRate (V K S α : ℝ) (hα : α ≠ 0) :
    uncompetitiveRate V K S α =
      mmRate (apparentVmax V α) (apparentKm K 1 α) S := by
  rw [uncompetitiveRate_eq_mixedRate]
  exact mixedRate_eq_mmRate V K S 1 α hα

/-- At `α = 1` the uncompetitive law is the uninhibited Michaelis–Menten
law with the same `V` and `K`. -/
theorem uncompetitiveRate_one_eq_mmRate (V K S : ℝ) :
    uncompetitiveRate V K S 1 = mmRate V K S := by
  unfold uncompetitiveRate mmRate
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

/-- The Michaelis constant is exactly the substrate concentration at which the
Michaelis–Menten rate is half-maximal. -/
theorem mmRate_half_iff {V K S : ℝ} (hV : 0 < V) (hK : 0 < K) (hS : 0 ≤ S) :
    mmRate V K S = V / 2 ↔ S = K := by
  have hd : 0 < K + S := add_pos_of_pos_of_nonneg hK hS
  constructor
  · intro h
    have h' : V * S = (V / 2) * (K + S) := by
      unfold mmRate at h
      exact (div_eq_iff (ne_of_gt hd)).mp h
    have hVne : V ≠ 0 := ne_of_gt hV
    have h2 : V * S = V * K := by nlinarith
    exact mul_left_cancel₀ hVne h2
  · intro h
    rw [h]
    exact mmRate_half (ne_of_gt hK)

/-- The maximum-velocity parameter of the Michaelis–Menten law is its substrate
asymptote: `mmRate V K S → V` as `S → ∞`. -/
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
    filter_upwards [Filter.eventually_ne_atTop (0 : ℝ),
      Filter.eventually_gt_atTop (-K)] with S hSne hSgt
    have hKSpos : 0 < K + S := by linarith
    exact (hkey S hSne (ne_of_gt hKSpos)).symm
  exact Filter.Tendsto.congr' hev h3

/-- The uncompetitive rate tends to its apparent maximum velocity `V/α` as the
substrate concentration tends to infinity. -/
theorem uncompetitiveRate_tendsto (V K α : ℝ) (hα : α ≠ 0) :
    Filter.Tendsto (fun S => uncompetitiveRate V K S α) Filter.atTop
      (nhds (apparentVmax V α)) := by
  have hfun : (fun S => uncompetitiveRate V K S α) =
      (fun S => mmRate (apparentVmax V α) (apparentKm K 1 α) S) :=
    funext fun S => uncompetitiveRate_eq_mmRate V K S α hα
  rw [hfun]
  exact mmRate_tendsto _ _

/-- Half-saturation for the uncompetitive law: at substrate concentration
`apparentKm K 1 α = K/α`, the rate is exactly half of the apparent maximum
velocity `V/α`. -/
theorem uncompetitiveRate_half {V K α : ℝ} (hK : K ≠ 0) (hα : α ≠ 0) :
    uncompetitiveRate V K (apparentKm K 1 α) α = apparentVmax V α / 2 := by
  have hAK : apparentKm K 1 α ≠ 0 := by
    simpa [apparentKm] using div_ne_zero hK hα
  rw [uncompetitiveRate_eq_mmRate V K (apparentKm K 1 α) α hα]
  rw [mmRate_half hAK]

/-- The apparent Michaelis constant `K/α` is exactly the substrate
concentration at which the uncompetitive rate is half of `V/α`. -/
theorem uncompetitiveRate_half_iff {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) (hS : 0 ≤ S) :
    uncompetitiveRate V K S α = apparentVmax V α / 2 ↔
      S = apparentKm K 1 α := by
  have hV' : 0 < apparentVmax V α := by
    unfold apparentVmax
    exact div_pos hV hα
  have hK' : 0 < apparentKm K 1 α := by
    unfold apparentKm
    exact div_pos (mul_pos zero_lt_one hK) hα
  rw [uncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)]
  exact mmRate_half_iff hV' hK' hS

/-! ## Positivity, upper bound and monotonicity -/

/-- The uncompetitive rate is strictly positive under the card's positivity
regime. -/
theorem uncompetitiveRate_pos {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    0 < uncompetitiveRate V K S α := by
  unfold uncompetitiveRate
  exact div_pos (mul_pos hV hS) (add_pos hK (mul_pos hα hS))

/-- At zero substrate the uncompetitive rate vanishes. -/
theorem uncompetitiveRate_zero (V K α : ℝ) : uncompetitiveRate V K 0 α = 0 := by
  unfold uncompetitiveRate
  simp

/-- The Michaelis–Menten rate stays strictly below its maximum-velocity
parameter at finite positive substrate. -/
theorem mmRate_lt_max {V K S : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) : mmRate V K S < V := by
  have hden : 0 < K + S := add_pos hK hS
  unfold mmRate
  rw [div_lt_iff₀ hden]
  nlinarith [mul_pos hV hK]

/-- The uncompetitive rate stays strictly below the apparent maximum velocity
`V/α` at finite positive substrate. -/
theorem uncompetitiveRate_lt_apparentVmax {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    uncompetitiveRate V K S α < apparentVmax V α := by
  have hV' : 0 < apparentVmax V α := by
    unfold apparentVmax
    exact div_pos hV hα
  have hK' : 0 < apparentKm K 1 α := by
    unfold apparentKm
    exact div_pos (mul_pos zero_lt_one hK) hα
  rw [uncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)]
  exact mmRate_lt_max hV' hK' hS

/-- The apparent maximum velocity `V/α` is strictly positive. -/
theorem apparentVmax_pos {V α : ℝ} (hV : 0 < V) (hα : 0 < α) :
    0 < apparentVmax V α := by
  unfold apparentVmax
  exact div_pos hV hα

/-- The apparent Michaelis constant `K/α` is strictly positive in the
uncompetitive specialization. -/
theorem apparentKm_pos {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    0 < apparentKm K 1 α := by
  unfold apparentKm
  exact div_pos (mul_pos zero_lt_one hK) hα

/-- The uncompetitive rate is strictly increasing in the substrate
concentration on the physically admissible domain `S ≥ 0`. -/
theorem uncompetitiveRate_strictMonoOn {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    StrictMonoOn (fun S : ℝ => uncompetitiveRate V K S α) (Set.Ici 0) := by
  intro a ha b hb hab
  have hda : 0 < K + α * a :=
    add_pos_of_pos_of_nonneg hK (mul_nonneg (le_of_lt hα) ha)
  have hdb : 0 < K + α * b :=
    add_pos_of_pos_of_nonneg hK
      (mul_nonneg (le_of_lt hα) (le_trans ha (le_of_lt hab)))
  unfold uncompetitiveRate
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith [mul_pos (mul_pos hV hK) (sub_pos.mpr hab)]

/-- At fixed positive substrate concentration, increasing the uncompetitive
factor `α` strictly lowers the rate. -/
theorem uncompetitiveRate_strictAnti_alpha {V K S α₁ α₂ : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ < α₂) :
    uncompetitiveRate V K S α₂ < uncompetitiveRate V K S α₁ := by
  have hα₂ : 0 < α₂ := lt_trans hα₁ hα₁₂
  have hd₁ : 0 < K + α₁ * S := add_pos hK (mul_pos hα₁ hS)
  have hd₂ : 0 < K + α₂ * S := add_pos hK (mul_pos hα₂ hS)
  unfold uncompetitiveRate
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith [mul_pos (mul_pos (mul_pos hV hS) hS) (sub_pos.mpr hα₁₂)]

/-- An uncompetitive factor `α > 1` strictly lowers the rate relative to the
uninhibited `α = 1` law at fixed positive substrate. -/
theorem uncompetitiveRate_lt_uninhibited {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    uncompetitiveRate V K S α < uncompetitiveRate V K S 1 :=
  uncompetitiveRate_strictAnti_alpha hV hK hS zero_lt_one hα

/-- The same comparison against the uninhibited Michaelis–Menten rate
`V S/(K + S)`. -/
theorem uncompetitiveRate_lt_mmRate {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    uncompetitiveRate V K S α < mmRate V K S := by
  rw [← uncompetitiveRate_one_eq_mmRate]
  exact uncompetitiveRate_lt_uninhibited hV hK hS hα

/-! ## Both apparent parameters are divided by the same factor -/

/-- Multiplying the apparent maximum velocity `V/α` by `α` recovers `V`, and
multiplying the apparent Michaelis constant `K/α` by `α` recovers `K`. -/
theorem apparent_parameters_scale {V K α : ℝ} (hα : α ≠ 0) :
    apparentVmax V α * α = V ∧ apparentKm K 1 α * α = K := by
  constructor
  · unfold apparentVmax
    field_simp [hα]
  · unfold apparentKm
    field_simp [hα]

/-- The apparent maximum velocity and apparent Michaelis constant are lowered
by the identical factor: their ratios to the uninhibited parameters are equal
for positive `V`, `K`, `α`. -/
theorem apparent_parameters_ratio_eq {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    apparentVmax V α / V = apparentKm K 1 α / K := by
  unfold apparentVmax apparentKm
  field_simp [ne_of_gt hV, ne_of_gt hK, ne_of_gt hα]

/-- For `α > 1` the apparent maximum velocity `V/α` is strictly below `V`. -/
theorem apparentVmax_lt_V_of_one_lt {V α : ℝ} (hV : 0 < V) (hα : 1 < α) :
    apparentVmax V α < V := by
  unfold apparentVmax
  rw [div_lt_iff₀ (lt_trans zero_lt_one hα)]
  exact lt_mul_of_one_lt_right hV hα

/-- For `α > 1` the apparent Michaelis constant `K/α` is strictly below `K`. -/
theorem apparentKm_lt_K_of_one_lt {K α : ℝ} (hK : 0 < K) (hα : 1 < α) :
    apparentKm K 1 α < K := by
  unfold apparentKm
  rw [div_lt_iff₀ (lt_trans zero_lt_one hα)]
  nlinarith

/-- The uncompetitive rate is at most the apparent maximum velocity under
nonnegative substrate, with equality only in the zero-substrate totalized
case. -/
theorem uncompetitiveRate_le_apparentVmax {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 ≤ S) (hα : 0 < α) :
    uncompetitiveRate V K S α ≤ apparentVmax V α := by
  rcases lt_or_eq_of_le hS with hSpos | rfl
  · exact le_of_lt (uncompetitiveRate_lt_apparentVmax hV hK hSpos hα)
  · rw [uncompetitiveRate_zero]
    exact le_of_lt (apparentVmax_pos hV hα)

end UNCOMP

/- ===== source module: Proofs/Mechanism.lean ===== -/

/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Rapid-equilibrium mechanism proof module / 快速平衡机制证明模块.

  This module derives the uncompetitive-inhibition rate law from the declared
  rapid-equilibrium single-site mechanism:

  * `E + S ⇌ ES` with dissociation constant `K_s` (kernel
    `PreEquilibriumApprox` carried by `substrateBinding`);
  * `ES + I ⇌ ESI` with dissociation constant `K_i` (kernel
    `PreEquilibriumApprox` carried by `inhibitorBinding`);
  * the inhibitor binds only the ES complex, so no `E + I` competitive branch
    and no free-enzyme inhibitor complex appear;
  * enzyme conservation normalizes the three fractions to one;
  * the product-formation rate is `v = V_max · [ES]/E_T`.

  The resulting rate is exactly the card's law with `α = 1 + I/K_i`:
  `v = V_max S/(K_s + α S)`.  In particular both the apparent maximum
  velocity `V_max/α` and the apparent Michaelis constant `K_s/α` are lowered
  by the same factor `α`, while the substrate asymptote is `V_max/α`.

  Every modelling assumption is an explicit field of `RapidEquilibrium` or an
  explicit hypothesis of the theorem; nothing is hidden in a typeclass.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace UNCOMP

namespace RapidEquilibrium

variable (M : RapidEquilibrium)

/-! ## Positivity of the derived parameters -/

/-- The substrate dissociation constant `K_s` is positive. -/
theorem Ks_pos : 0 < M.Ks :=
  M.substrateBinding.K_eq_pos

/-- The inhibitor dissociation constant `K_i` is positive. -/
theorem Ki_pos : 0 < M.Ki :=
  M.inhibitorBinding.K_eq_pos

/-- The rapid-equilibrium uncompetitive factor `α = 1 + I/K_i` is positive. -/
theorem alpha_pos : 0 < M.alpha := by
  unfold alpha
  have hI : 0 ≤ M.I / M.Ki := div_nonneg M.I_nonneg (le_of_lt M.Ki_pos)
  linarith

/-- For a positive inhibitor concentration the uncompetitive factor `α` is
strictly greater than one. -/
theorem one_lt_alpha (hI : 0 < M.I) : 1 < M.alpha := by
  unfold alpha
  have hI' : 0 < M.I / M.Ki := div_pos hI M.Ki_pos
  linarith

/-- The equilibrium denominator `D(S)` is positive for nonnegative substrate
concentration. -/
theorem D_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.D S := by
  have hKS : 0 < M.Ks + S := add_pos_of_pos_of_nonneg M.Ks_pos hS
  have hESI : 0 ≤ S * (M.I / M.Ki) :=
    mul_nonneg hS (div_nonneg M.I_nonneg (le_of_lt M.Ki_pos))
  unfold D
  exact add_pos_of_pos_of_nonneg hKS hESI

/-- The denominator can be written through the uncompetitive factor:
`D(S) = K_s + α S`. -/
theorem D_eq (S : ℝ) : M.D S = M.Ks + M.alpha * S := by
  unfold D alpha
  ring

/-! ## Enzyme conservation in fractions -/

/-- The free-enzyme, ES and ESI fractions sum to one: the single-site
uncompetitive mechanism conserves total enzyme. -/
theorem fraction_sum {S : ℝ} (hS : 0 ≤ S) :
    M.freeFraction S + M.esFraction S + M.esiFraction S = 1 := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  unfold freeFraction esFraction esiFraction
  rw [← add_div, ← add_div]
  rw [show M.Ks + S + S * (M.I / M.Ki) = M.D S from rfl]
  exact div_self hD

/-! ## The mechanism rate is the uncompetitive rate law -/

/-- The rapid-equilibrium product-formation rate is exactly the
uncompetitive-inhibition law with `α = 1 + I/K_i`. -/
theorem rate_eq_uncompetitiveRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = uncompetitiveRate M.Vmax M.Ks S M.alpha := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  unfold rate esFraction uncompetitiveRate
  rw [M.D_eq S]
  field_simp [hD]

/-- The rapid-equilibrium mechanism rate is the mixed-inhibition law with
free-enzyme factor `1` and ES factor `α`. -/
theorem rate_eq_mixedRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = mixedRate M.Vmax M.Ks S 1 M.alpha := by
  rw [M.rate_eq_uncompetitiveRate S hS, uncompetitiveRate_eq_mixedRate]

/-- The mechanism rate is the Michaelis–Menten law with apparent maximum
velocity `V_max/α` and apparent Michaelis constant `K_s/α`. -/
theorem rate_eq_mmRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S =
      mmRate (apparentVmax M.Vmax M.alpha) (apparentKm M.Ks 1 M.alpha) S := by
  rw [M.rate_eq_uncompetitiveRate S hS,
    uncompetitiveRate_eq_mmRate M.Vmax M.Ks S M.alpha (ne_of_gt M.alpha_pos)]

/-- The mechanism's apparent parameter pair is `(V_max/α, K_s/α)`. -/
theorem apparentParameters_eq :
    apparentVmax M.Vmax M.alpha = M.Vmax / M.alpha ∧
      apparentKm M.Ks 1 M.alpha = M.Ks / M.alpha := by
  constructor
  · exact apparentVmax_eq M.Vmax M.alpha
  · exact apparentKm_eq M.Ks M.alpha

/-- A positive inhibitor concentration strictly lowers the apparent maximum
velocity below `V_max`. -/
theorem apparentVmax_lt_Vmax (hI : 0 < M.I) :
    apparentVmax M.Vmax M.alpha < M.Vmax :=
  apparentVmax_lt_V_of_one_lt M.Vmax_pos (M.one_lt_alpha hI)

/-- A positive inhibitor concentration strictly lowers the apparent Michaelis
constant below `K_s`. -/
theorem apparentKm_lt_Ks (hI : 0 < M.I) :
    apparentKm M.Ks 1 M.alpha < M.Ks :=
  apparentKm_lt_K_of_one_lt M.Ks_pos (M.one_lt_alpha hI)

/-! ## Range, monotonicity and asymptote -/

/-- The mechanism rate is strictly positive for positive substrate
concentration. -/
theorem rate_pos {S : ℝ} (hS : 0 < S) : 0 < M.rate S := by
  rw [M.rate_eq_uncompetitiveRate S (le_of_lt hS)]
  exact uncompetitiveRate_pos M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate stays strictly below its apparent maximum velocity at
finite positive substrate concentration. -/
theorem rate_lt_apparentVmax {S : ℝ} (hS : 0 < S) :
    M.rate S < apparentVmax M.Vmax M.alpha := by
  rw [M.rate_eq_uncompetitiveRate S (le_of_lt hS)]
  exact uncompetitiveRate_lt_apparentVmax M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate tends to its apparent maximum velocity `V_max/α` as
`S → ∞`. -/
theorem rate_tendsto :
    Filter.Tendsto (fun S => M.rate S) Filter.atTop
      (nhds (apparentVmax M.Vmax M.alpha)) := by
  have hev : (fun S => M.rate S) =ᶠ[Filter.atTop]
      (fun S => uncompetitiveRate M.Vmax M.Ks S M.alpha) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    exact M.rate_eq_uncompetitiveRate S hS
  exact Filter.Tendsto.congr' hev.symm
    (uncompetitiveRate_tendsto M.Vmax M.Ks M.alpha (ne_of_gt M.alpha_pos))

/-- With a positive inhibitor concentration the mechanism rate is strictly
below the uninhibited Michaelis–Menten rate at the same substrate
concentration. -/
theorem rate_lt_uninhibited {S : ℝ} (hS : 0 < S) (hI : 0 < M.I) :
    M.rate S < mmRate M.Vmax M.Ks S := by
  rw [M.rate_eq_uncompetitiveRate S (le_of_lt hS)]
  exact uncompetitiveRate_lt_mmRate M.Vmax_pos M.Ks_pos hS (M.one_lt_alpha hI)

/-! ## Kernel-interface projection -/

/-- The mechanism rate law packaged through `ChemLean.Kernel.RateLaw`
evaluates to `M.rate`. -/
theorem rateLaw_rate (S : ℝ) : M.rateLaw.rate S = M.rate S := rfl

end RapidEquilibrium

end UNCOMP

/- ===== source module: Proofs/Examples.lean ===== -/

/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Concrete witnesses / 具体见证.

  This module provides non-triviality checks: concrete numeric instances of
  the uncompetitive-inhibition law, the mixed-law specialization, the two
  apparent parameters and their common factor, half-saturation, the strict
  upper bound `V/α`, and a fully instantiated rapid-equilibrium mechanism.

  The example mechanism uses `V_max = 12`, substrate binding
  `k_forward = 1`, `k_reverse = 1/2` (so `K_s = 2`), inhibitor binding to ES
  with `k_forward = 1`, `k_reverse = 1/4` (so `K_i = 4`), and inhibitor
  concentration `I = 12`, giving `α = 4`.  At `S = 6` the rate is
  `12·6/(2 + 4·6) = 36/13`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace UNCOMP

open ChemLean.Kernel

namespace Examples

/-! ## Numeric witnesses for the card's rate law -/

/-- The uncompetitive rate at `V = 12, K = 2, S = 6, α = 4` is `36/13`. -/
theorem uncompetitive_concrete :
    uncompetitiveRate 12 2 6 4 = 36 / 13 := by
  norm_num [uncompetitiveRate]

/-- The mixed-inhibition law at free-enzyme factor `1` and ES factor `4`
agrees with the uncompetitive rate on the same instance. -/
theorem mixed_alpha_one_concrete :
    mixedRate 12 2 6 1 4 = 36 / 13 := by
  norm_num [mixedRate]

/-- The apparent maximum velocity at `V = 12, α = 4` is `3`. -/
theorem apparentVmax_concrete : apparentVmax 12 4 = 3 := by
  norm_num [apparentVmax]

/-- The apparent Michaelis constant at `K = 2, α = 4` is `1/2`. -/
theorem apparentKm_concrete : apparentKm 2 1 4 = 1 / 2 := by
  norm_num [apparentKm]

/-- Both apparent parameters are divided by the same factor `4` on the
concrete instance. -/
theorem same_factor_concrete :
    apparentVmax 12 4 / 12 = apparentKm 2 1 4 / 2 := by
  norm_num [apparentVmax, apparentKm]

/-- Half-saturation: at `S = K/α = 1/2` the rate is exactly `(V/α)/2 = 3/2`. -/
theorem half_saturation_concrete :
    uncompetitiveRate 12 2 (1 / 2) 4 = 3 / 2 := by
  norm_num [uncompetitiveRate]

/-- The rate stays strictly below the apparent maximum velocity on the
concrete instance. -/
theorem rate_lt_apparent_concrete :
    uncompetitiveRate 12 2 6 4 < apparentVmax 12 4 := by
  norm_num [uncompetitiveRate, apparentVmax]

/-- For `α = 4 > 1` both apparent parameters are strictly below their
uninhibited values on the concrete instance. -/
theorem both_apparent_lower_concrete :
    apparentVmax 12 4 < 12 ∧ apparentKm 2 1 4 < 2 := by
  norm_num [apparentVmax, apparentKm]

/-- An uncompetitive factor `α = 4` lowers the rate relative to the
uninhibited `α = 1` law on the concrete instance. -/
theorem inhibited_lt_uninhibited_concrete :
    uncompetitiveRate 12 2 6 4 < uncompetitiveRate 12 2 6 1 := by
  norm_num [uncompetitiveRate]

/-! ## A fully instantiated rapid-equilibrium mechanism -/

/-- Substrate binding equilibrium with `k_forward = 1` and
`k_reverse = 1/2`, so `K_s = 2`. -/
noncomputable def exampleSubstrateBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 2
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- ES–inhibitor binding equilibrium with `k_forward = 1` and
`k_reverse = 1/4`, so `K_i = 4`. -/
noncomputable def exampleInhibitorBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 4
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- The example uncompetitive-inhibition mechanism: `V_max = 12`,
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

/-- The example uncompetitive factor is `α = 1 + 12/4 = 4`. -/
theorem exampleMechanism_alpha : exampleMechanism.alpha = 4 := by
  unfold RapidEquilibrium.alpha
  rw [exampleMechanism_Ki]
  norm_num [exampleMechanism]

/-- The example mechanism rate at `S = 6` is `36/13`. -/
theorem exampleMechanism_rate_six : exampleMechanism.rate 6 = 36 / 13 := by
  have h := exampleMechanism.rate_eq_uncompetitiveRate 6 (by norm_num : (0 : ℝ) ≤ 6)
  rw [h]
  rw [show exampleMechanism.Vmax = 12 from rfl, exampleMechanism_Ks,
    exampleMechanism_alpha]
  norm_num [uncompetitiveRate]

/-- The example mechanism conserves enzyme in fractions. -/
theorem exampleMechanism_fraction_sum :
    exampleMechanism.freeFraction 6 + exampleMechanism.esFraction 6 +
      exampleMechanism.esiFraction 6 = 1 := by
  have h := exampleMechanism.fraction_sum (S := 6) (by norm_num : (0 : ℝ) ≤ 6)
  simpa using h

/-- The example mechanism rate is strictly below its apparent maximum
velocity. -/
theorem exampleMechanism_rate_lt_apparentVmax :
    exampleMechanism.rate 6 < apparentVmax 12 4 := by
  rw [exampleMechanism_rate_six]
  norm_num [apparentVmax]

/-- The example inhibitor strictly lowers both apparent parameters. -/
theorem exampleMechanism_both_apparent_lower :
    apparentVmax exampleMechanism.Vmax exampleMechanism.alpha <
        exampleMechanism.Vmax ∧
      apparentKm exampleMechanism.Ks 1 exampleMechanism.alpha <
        exampleMechanism.Ks := by
  constructor
  · exact exampleMechanism.apparentVmax_lt_Vmax (by norm_num : (0 : ℝ) < 12)
  · exact exampleMechanism.apparentKm_lt_Ks (by norm_num : (0 : ℝ) < 12)

/-- The example mechanism rate is strictly below the uninhibited
Michaelis–Menten rate at `S = 6`. -/
theorem exampleMechanism_rate_lt_uninhibited :
    exampleMechanism.rate 6 < mmRate 12 2 6 := by
  have h := exampleMechanism.rate_lt_uninhibited (S := 6)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 12)
  rw [exampleMechanism_Ks] at h
  exact h

end Examples

end UNCOMP

/- ===== source module: Proofs.lean ===== -/

/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Proof aggregator / 证明聚合模块.

  Re-exports the algebraic core (`Proofs.Basic`), the rapid-equilibrium
  mechanism derivation (`Proofs.Mechanism`) and the concrete witnesses
  (`Proofs.Examples`).  `Statements` imports only this module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

/- ===== source module: Statements.lean ===== -/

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

/- ===== source module: Theory.lean ===== -/

/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对正的 V、K、S、α，反竞争性抑制速率为 v=VS/(K+αS)，由混合抑制速率律取
  α=1 得到。表观最大速率 V/α 与表观 Michaelis 常数 K/α 都按同一因子 α 降低。
  该结论假设快速平衡单位点模型和理想反竞争行为，不覆盖部分抑制机制。

  Theory Card (statement_en):
  For positive V, K, S, and α, the uncompetitive rate is v = V S/(K+α S),
  obtained from the mixed-inhibition law with α=1. Both the apparent maximum
  velocity V/α and the apparent Michaelis constant K/α are reduced by the same
  factor α. The statement assumes the rapid-equilibrium single-site model and
  ideal uncompetitive behavior; it does not cover partial mechanisms.

  Module layout / 模块布局:
  * `Definitions` — the Michaelis–Menten form `mmRate`, the mixed-inhibition
    law `mixedRate`, the uncompetitive law `uncompetitiveRate`, the apparent
    parameters `apparentVmax` and `apparentKm`, the kernel `RateLaw` adapters,
    and the rapid-equilibrium single-site mechanism `RapidEquilibrium` with its
    derived constants, enzyme fractions and rate.
  * `Proofs.Basic` — the algebraic core: mixed-law specialization,
    apparent-parameter reparametrization, half-saturation at `K/α`, positivity,
    the strict upper bound `V/α`, monotonicity in `S`, strict decrease in `α`,
    the substrate asymptote `V/α`, and common-factor scaling.
  * `Proofs.Mechanism` — the rapid-equilibrium derivation: enzyme-fraction
    conservation, `rate = V_max S/(K_s + α S)` with `α = 1 + I/K_i`, lowered
    apparent parameters, and the asymptote `V_max/α`.
  * `Proofs.Examples` — concrete numeric witnesses, including a fully
    instantiated mechanism with `V_max = 12`, `K_s = 2`, `K_i = 4`, `I = 12`
    (hence `α = 4`) and rate `36/13` at `S = 6`.
  * `Proofs` — proof hub re-exporting the three proof modules.
  * `Statements` — the card-level statements: the primary conjunction
    `uncompetitive_inhibition_law`, the individual card clauses, the apparent-
    parameter comparison results, and the mechanism-level derivations.
  * `Theory` — this root module, importing `Statements`.

  Scope notes / 范围说明:
  * The card-facing theorems treat `α` as the card's primitive positive
    inhibition factor; the identification `α = 1 + I/K_i` is used only in the
    rapid-equilibrium mechanism results, where it is derived from the explicit
    structure fields.
  * "Both apparent parameters are reduced by the same factor α" is formalized
    as `V/α` and `K/α`, with equal ratio to `V` and `K`; strict lowering is a
    separate theorem under the chemical regime `α > 1`.
  * The card's non-coverage of partial mechanisms is a scope boundary, not a
    theorem hypothesis; it is recorded in `report.json` (`limitations`).  No
    additional physical bridge premise is introduced.
  * `report.json` records the rapid-equilibrium modelling assumptions
    (substrate binding, inhibitor binding only to ES, enzyme conservation,
    slow catalytic step) as conditional `premise_gaps`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Kinetics`.  The umbrella `Mathlib`
  module is deliberately avoided; only minimal tactic/topology modules are
  imported by the proof modules.
-/