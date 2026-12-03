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
import Definitions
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
