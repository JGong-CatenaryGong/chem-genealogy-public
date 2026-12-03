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
