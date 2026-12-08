import Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Landau–Zener transition (TH-000008): statements and proofs

Part I collects the elementary positivity facts about the Landau–Zener exponent.
Part II proves the card statement together with its probability content.
Part III proves the results that make the artifact usable for relation analysis:
the `ℏ`-to-`h` convention conversion, strict monotonicity in the sweep slope and
in the coupling, the zero-coupling and half-transition characterisations, the
logarithmic ratio law, the linear-sweep differential characterisation, the
strong-coupling (adiabatic) limit, and SI dimensional consistency.
-/

namespace LZ

open ChemLean.Kernel

/-! ## Part I: elementary facts about the exponent -/

theorem abs_slope_pos (M : LandauZenerModel) : 0 < |M.α| := abs_pos.mpr M.α_ne

theorem denom_pos (M : LandauZenerModel) : 0 < M.hbar * |M.α| :=
  mul_pos M.hbar_pos (abs_slope_pos M)

theorem denom_ne_zero (M : LandauZenerModel) : M.hbar * |M.α| ≠ 0 :=
  ne_of_gt (denom_pos M)

theorem numerator_pos (M : LandauZenerModel) (hV : M.V ≠ 0) :
    0 < 2 * Real.pi * M.V ^ 2 :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_iff.mpr hV)

theorem exponent_nonneg (M : LandauZenerModel) : 0 ≤ M.exponent := by
  have hnum : 0 ≤ 2 * Real.pi * M.V ^ 2 := by positivity
  exact div_nonneg hnum (denom_pos M).le

theorem exponent_pos (M : LandauZenerModel) (hV : M.V ≠ 0) : 0 < M.exponent :=
  div_pos (numerator_pos M hV) (denom_pos M)

theorem exponent_eq_zero_iff (M : LandauZenerModel) : M.exponent = 0 ↔ M.V = 0 := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  show 2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|) = 0 ↔ _
  rw [div_eq_zero_iff]
  simp [denom_ne_zero M, hpi]

/-- The exponent as a positive constant times `V²`; this is the form used for
the strong-coupling limit. -/
theorem exponent_eq_const_mul_sq (M : LandauZenerModel) :
    M.exponent = (2 * Real.pi / (M.hbar * |M.α|)) * M.V ^ 2 := by
  show 2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|) = _
  ring

theorem exponent_const_pos (M : LandauZenerModel) :
    0 < 2 * Real.pi / (M.hbar * |M.α|) :=
  div_pos (by positivity) (denom_pos M)

theorem hbarOf_pos (C : PhysicalConstants) : 0 < hbarOf C :=
  div_pos C.h_pos (by positivity)

/-! ## Part II: the card statement -/

/-- **Main theorem.** For the card's linear-sweep two-level model with constant
coupling `V`, slope `α ≠ 0` and `ℏ > 0`, the diabatic survival probability is
`exp (-Ξ)` with `Ξ = 2 π V² / (ℏ |α|)`, the adiabatic survival probability is its
complement `1 - P_dia`, the two probabilities sum to `1`, and both lie in the
closed unit interval.  When the coupling is nonzero both lie in the open unit
interval.

The first two conjuncts are the card's law; the remaining conjuncts are genuine
consequences proved from `α ≠ 0` and `ℏ > 0` via positivity of the exponent and
strict monotonicity of `Real.exp`. -/
theorem landauZener_transition (M : LandauZenerModel) :
    M.diabaticSurvival = Real.exp (-(2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|))) ∧
    M.adiabaticSurvival = 1 - Real.exp (-(2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|))) ∧
    M.diabaticSurvival + M.adiabaticSurvival = 1 ∧
    0 < M.diabaticSurvival ∧ M.diabaticSurvival ≤ 1 ∧
    0 ≤ M.adiabaticSurvival ∧ M.adiabaticSurvival < 1 ∧
    (M.V ≠ 0 → M.diabaticSurvival < 1 ∧ 0 < M.adiabaticSurvival) := by
  have hP : 0 < M.diabaticSurvival := Real.exp_pos _
  have hle : M.diabaticSurvival ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (exponent_nonneg M))
  refine ⟨rfl, rfl, ?_, hP, hle, sub_nonneg.mpr hle, ?_, ?_⟩
  · show M.diabaticSurvival + (1 - M.diabaticSurvival) = 1
    ring
  · show 1 - M.diabaticSurvival < 1
    exact sub_lt_self 1 hP
  · intro hV
    have hlt : M.diabaticSurvival < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (exponent_pos M hV))
    exact ⟨hlt, sub_pos.mpr hlt⟩

/-! ## Part III: relation-relevant consequences -/

/-- Re-expressing the exponent through the shared kernel Planck constant `h`
instead of `ℏ`: with `ℏ = h / (2 π)` one gets `Ξ = 4 π² V² / (h |α|)`. -/
theorem exponent_eq_h_convention (M : LandauZenerModel) (C : PhysicalConstants)
    (h : M.hbar = hbarOf C) :
    M.exponent = 4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hh : C.h ≠ 0 := ne_of_gt C.h_pos
  have ha : |M.α| ≠ 0 := ne_of_gt (abs_slope_pos M)
  simp only [LandauZenerModel.exponent, h, hbarOf]
  field_simp
  ring

/-- The card statement in the `h` convention: both survival probabilities
written with the kernel Planck constant `h` rather than `ℏ`. -/
theorem landauZener_h_convention (M : LandauZenerModel) (C : PhysicalConstants)
    (h : M.hbar = hbarOf C) :
    M.diabaticSurvival = Real.exp (-(4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|))) ∧
    M.adiabaticSurvival = 1 - Real.exp (-(4 * Real.pi ^ 2 * M.V ^ 2 / (C.h * |M.α|))) := by
  have hx := exponent_eq_h_convention M C h
  refine ⟨?_, ?_⟩
  · show Real.exp (-M.exponent) = _
    rw [hx]
  · show 1 - Real.exp (-M.exponent) = _
    rw [hx]

/-- A faster sweep (larger `|α|`) at fixed coupling and `ℏ` strictly increases
the diabatic survival probability: the sudden limit favours staying diabatic. -/
theorem diabaticSurvival_mono_slope (M N : LandauZenerModel)
    (hV : M.V = N.V) (hh : M.hbar = N.hbar) (hV0 : M.V ≠ 0)
    (hα : |M.α| < |N.α|) :
    M.diabaticSurvival < N.diabaticSurvival := by
  have h1 : M.hbar * |M.α| < M.hbar * |N.α| := mul_lt_mul_of_pos_left hα M.hbar_pos
  have hΞ : N.exponent < M.exponent := by
    simpa only [LandauZenerModel.exponent, ← hV, ← hh] using
      div_lt_div_of_pos_left (numerator_pos M hV0) (denom_pos M) h1
  exact Real.exp_lt_exp.mpr (neg_lt_neg hΞ)

/-- A stronger coupling (larger `|V|`) at fixed sweep and `ℏ` strictly decreases
the diabatic survival probability: strong coupling favours adiabatic following. -/
theorem diabaticSurvival_anti_coupling (M N : LandauZenerModel)
    (hα : M.α = N.α) (hh : M.hbar = N.hbar) (hV : |M.V| < |N.V|) :
    N.diabaticSurvival < M.diabaticSurvival := by
  have hsq : M.V ^ 2 < N.V ^ 2 := by
    have h := pow_lt_pow_left₀ hV (abs_nonneg M.V) (n := 2) (by norm_num)
    simpa only [sq_abs] using h
  have hΞ : M.exponent < N.exponent := by
    rw [exponent_eq_const_mul_sq M, exponent_eq_const_mul_sq N, ← hα, ← hh]
    exact mul_lt_mul_of_pos_left hsq (exponent_const_pos M)
  exact Real.exp_lt_exp.mpr (neg_lt_neg hΞ)

/-- Zero-coupling (fully sudden) limit: the diabatic survival probability is `1`
exactly when the coupling vanishes. -/
theorem diabaticSurvival_eq_one_iff (M : LandauZenerModel) :
    M.diabaticSurvival = 1 ↔ M.V = 0 := by
  show Real.exp (-M.exponent) = 1 ↔ _
  rw [Real.exp_eq_one_iff, neg_eq_zero, exponent_eq_zero_iff]

/-- The complementary statement: the adiabatic survival probability vanishes
exactly when the coupling vanishes. -/
theorem adiabaticSurvival_eq_zero_iff (M : LandauZenerModel) :
    M.adiabaticSurvival = 0 ↔ M.V = 0 := by
  show 1 - M.diabaticSurvival = 0 ↔ _
  rw [sub_eq_zero, eq_comm, diabaticSurvival_eq_one_iff]

theorem log_diabaticSurvival (M : LandauZenerModel) :
    Real.log M.diabaticSurvival = -M.exponent := Real.log_exp _

/-- Logarithmic ratio law at fixed sweep and `ℏ`: the log-survival difference is
linear in the difference of squared couplings. -/
theorem log_diabaticSurvival_ratio (M N : LandauZenerModel)
    (hh : M.hbar = N.hbar) (hα : M.α = N.α) :
    Real.log M.diabaticSurvival - Real.log N.diabaticSurvival
      = -(2 * Real.pi / (M.hbar * |M.α|)) * (M.V ^ 2 - N.V ^ 2) := by
  rw [log_diabaticSurvival, log_diabaticSurvival,
    exponent_eq_const_mul_sq M, exponent_eq_const_mul_sq N, ← hh, ← hα]
  ring

/-- Half-transition threshold: `P_dia = 1/2` exactly when
`V² = ℏ |α| log 2 / (2 π)`. -/
theorem diabaticSurvival_eq_half_iff (M : LandauZenerModel) :
    M.diabaticSurvival = 1 / 2 ↔
      M.V ^ 2 = M.hbar * |M.α| * Real.log 2 / (2 * Real.pi) := by
  have hpi : (2 * Real.pi) ≠ 0 := ne_of_gt (by positivity)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have key : Real.exp (-M.exponent) = 1 / 2 ↔ M.exponent = Real.log 2 := by
    constructor
    · intro h
      have h' := congrArg Real.log h
      rw [Real.log_exp, hlog] at h'
      exact neg_inj.mp h'
    · intro h
      rw [h, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      norm_num
  show Real.exp (-M.exponent) = 1 / 2 ↔ _
  rw [key, show M.exponent = 2 * Real.pi * M.V ^ 2 / (M.hbar * |M.α|) from rfl,
    div_eq_iff (denom_ne_zero M), eq_div_iff hpi]
  constructor <;> intro h <;> linear_combination h

/-! ### The linear sweep -/

theorem diabaticGap_eq (M : LandauZenerModel) (t : ℝ) : M.diabaticGap t = M.α * t := by
  simp [LandauZenerModel.diabaticGap, LandauZenerModel.sweep, AffineResponse.response]

/-- The sweep passes through the crossing at `t = 0`. -/
theorem diabaticGap_zero (M : LandauZenerModel) : M.diabaticGap 0 = 0 :=
  AffineResponse.response_zero M.sweep

/-- The card's "energy-difference slope `α`" is recovered as the two-point
difference quotient of the diabatic energy difference, via the shared kernel
affine-response interface. -/
theorem diabaticGap_two_point_slope (M : LandauZenerModel) {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) :
    (M.diabaticGap t₂ - M.diabaticGap t₁) / (t₂ - t₁) = M.α :=
  AffineResponse.two_point_slope M.sweep h

/-- Because `α ≠ 0`, the diabatic levels cross only at `t = 0`. -/
theorem diabaticGap_eq_zero_iff (M : LandauZenerModel) (t : ℝ) :
    M.diabaticGap t = 0 ↔ t = 0 := by
  rw [diabaticGap_eq, mul_eq_zero]
  simp [M.α_ne]

/-- The sweep is genuinely linear: its time derivative is the constant `α`. -/
theorem hasDerivAt_diabaticGap (M : LandauZenerModel) (t : ℝ) :
    HasDerivAt M.diabaticGap M.α t := by
  have h : M.diabaticGap = fun x : ℝ => M.α * x := by
    funext x
    exact diabaticGap_eq M x
  rw [h]
  simpa using (hasDerivAt_id t).const_mul M.α

/-! ### Strong-coupling (adiabatic) limit -/

/-- Adiabatic limit: at fixed sweep and `ℏ`, the diabatic survival probability
tends to `0` as the coupling grows without bound, so the adiabatic survival
probability tends to `1`. -/
theorem tendsto_diabaticSurvival_zero_coupling (M : LandauZenerModel) :
    Filter.Tendsto (fun V : ℝ => (M.withCoupling V).diabaticSurvival)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun V : ℝ => V ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num)
  have h2 : Filter.Tendsto (fun V : ℝ => (2 * Real.pi / (M.hbar * |M.α|)) * V ^ 2)
      Filter.atTop Filter.atTop := h1.const_mul_atTop (exponent_const_pos M)
  have h3 : Filter.Tendsto (fun V : ℝ => -((2 * Real.pi / (M.hbar * |M.α|)) * V ^ 2))
      Filter.atTop Filter.atBot := Filter.tendsto_neg_atBot_iff.mpr h2
  refine (Real.tendsto_exp_atBot.comp h3).congr ?_
  intro V
  have hx : (M.withCoupling V).exponent
      = (2 * Real.pi / (M.hbar * |M.α|)) * V ^ 2 := by
    rw [exponent_eq_const_mul_sq]
    simp [LandauZenerModel.withCoupling]
  show Real.exp (-((2 * Real.pi / (M.hbar * |M.α|)) * V ^ 2))
      = Real.exp (-(M.withCoupling V).exponent)
  rw [hx]

/-- The complementary adiabatic limit. -/
theorem tendsto_adiabaticSurvival_one_coupling (M : LandauZenerModel) :
    Filter.Tendsto (fun V : ℝ => (M.withCoupling V).adiabaticSurvival)
      Filter.atTop (nhds 1) := by
  have h := tendsto_diabaticSurvival_zero_coupling M
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa [LandauZenerModel.adiabaticSurvival] using h'

/-! ### SI dimensional consistency -/

/-- Action has the SI dimension of energy times time; this is the structural
fact behind dimensionlessness of the Landau–Zener exponent. -/
theorem action_eq_energy_add_time :
    Dimension.action = Dimension.energy + Dimension.time := by
  ext <;> rfl

/-- The exponent `Ξ = 2 π V² / (ℏ |α|)` is dimensionless when `V` is an energy,
`α` an energy per time and `ℏ` an action. -/
theorem exponentDimension_eq_dimensionless :
    exponentDimension = Dimension.dimensionless := by
  decide

end LZ