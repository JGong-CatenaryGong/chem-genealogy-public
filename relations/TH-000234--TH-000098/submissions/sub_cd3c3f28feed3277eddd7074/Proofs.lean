/-
  Proofs for the relation between TH-000234 (Restriction of Intramolecular
  Motion by Accessible-Configuration Confinement) and TH-000098 (Fluorescence
  Anisotropy and Perrin Rotational-Diffusion Relation).

  [English] The left confinement theorem gives `k(Dagg) ≤ k(Dsol)`.  Under the
  explicit lifetime bridge `τ(D) = (kr + k(D))⁻¹` the lifetime is ordered
  `τsol ≤ τagg`; substituting into the right-hand Perrin relation
  `r̄ = r0 θ / (τ + θ)` gives a sign-dependent ordering of the steady-state
  anisotropy.  The sign of `r0` (equivalently of `(3 cos²β - 1)/5`) controls
  the direction; at `r0 = 0` the anisotropy is zero and the lifetime ordering
  is observationally invisible.  The bridge and the shared-rotor assumptions
  are explicit hypotheses, not theorems of either accepted artifact.

  [中文] 左工件约束定理给出 `k(Dagg) ≤ k(Dsol)`。在显式寿命桥
  `τ(D) = (kr + k(D))⁻¹` 下，寿命满足 `τsol ≤ τagg`；代入右工件 Perrin 关系
  `r̄ = r0 θ / (τ + θ)`，得到稳态各向异性的符号依赖次序。`r0` 的符号（等价于
  `(3 cos²β - 1)/5` 的符号）决定方向；当 `r0 = 0` 时各向异性为零，寿命次序在
  观测上不可见。桥与共享转子假设均为显式假设，不由任一方已接受工件推出。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChemRelation

noncomputable section

variable {Q : Type*}

/-- The left-hand nonradiative funnel rate is nonnegative for `A > 0`,
    including the empty-funnel convention `k = 0` at `B = +∞`. -/
lemma domainRate_nonneg (M : RIMCONF.ConfinementModel Q) {A kB T : ℝ}
    (hA : 0 < A) (D : Set Q) :
    0 ≤ RIMCONF.domainRate M A kB T D := by
  unfold RIMCONF.domainRate
  exact RIMCONF.rateConstant_nonneg (le_of_lt hA) kB T
    (RIMCONF.domainBarrier M D)

/-- The composite total decay rate `kr + k(D)` is positive when `kr > 0` and
    `A > 0` (so `k(D) ≥ 0`). -/
lemma totalRate_pos (M : RIMCONF.ConfinementModel Q) {A kB T kr : ℝ}
    (hA : 0 < A) (hkr : 0 < kr) (D : Set Q) :
    0 < totalRate M A kB T kr D := by
  unfold totalRate
  have hk : 0 ≤ RIMCONF.domainRate M A kB T D := domainRate_nonneg M hA D
  linarith

/-- The composite lifetime `τ(D) = (kr + k(D))⁻¹` is positive. -/
lemma lifetimeOf_pos (M : RIMCONF.ConfinementModel Q) {A kB T kr : ℝ}
    (hA : 0 < A) (hkr : 0 < kr) (D : Set Q) :
    0 < lifetimeOf M A kB T kr D := by
  unfold lifetimeOf
  exact inv_pos.mpr (totalRate_pos M hA hkr D)

/-- **Left-to-lifetime ordering.**  The left confinement rate inequality
    `k(Dagg) ≤ k(Dsol)` implies `τsol ≤ τagg` under the lifetime bridge
    definition, because `x ↦ (kr + x)⁻¹` is antitone on nonnegative rates. -/
lemma lifetime_sol_le_agg (M : RIMCONF.ConfinementModel Q) {A kB T kr : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) (hkr : 0 < kr) :
    lifetimeOf M A kB T kr M.Dsol ≤ lifetimeOf M A kB T kr M.Dagg := by
  have hrate : RIMCONF.domainRate M A kB T M.Dagg ≤
      RIMCONF.domainRate M A kB T M.Dsol :=
    RIMCONF.rate_agg_le_sol M hA hkB hT
  unfold lifetimeOf totalRate
  have hagg : 0 < kr + RIMCONF.domainRate M A kB T M.Dagg := by
    have hk : 0 ≤ RIMCONF.domainRate M A kB T M.Dagg :=
      domainRate_nonneg M hA M.Dagg
    linarith
  have hsum : kr + RIMCONF.domainRate M A kB T M.Dagg ≤
      kr + RIMCONF.domainRate M A kB T M.Dsol := by
    linarith
  exact inv_anti₀ hagg hsum

/-- **Perrin form at the composite lifetime.**  The right-hand steady-state
    anisotropy at `τ(D)` equals `r0 θ / (τ(D) + θ)`. -/
lemma anisotropyOf_eq_perrin (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (D : Set Q) :
    anisotropyOf M A kB T kr θ r0 I0 D =
      r0 * θ / (lifetimeOf M A kB T kr D + θ) := by
  unfold anisotropyOf
  exact ANISO.steady_perrin I0 (lifetimeOf M A kB T kr D) r0 θ
    (lifetimeOf_pos M hA hkr D) hθ hI0

/-- **Standard Perrin form at the composite lifetime.**  The right-hand
    steady-state anisotropy at `τ(D)` equals `r0 / (1 + τ(D)/θ)`. -/
lemma anisotropyOf_eq_perrin_form (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (D : Set Q) :
    anisotropyOf M A kB T kr θ r0 I0 D =
      r0 / (1 + lifetimeOf M A kB T kr D / θ) := by
  unfold anisotropyOf
  exact ANISO.steady_perrin_form I0 (lifetimeOf M A kB T kr D) r0 θ
    (lifetimeOf_pos M hA hkr D) hθ hI0

/-- **Difference formula.**  The difference between the aggregate and solution
    steady anisotropies is exactly
    `r0 θ (τsol - τagg) / ((τagg + θ)(τsol + θ))`. -/
lemma anisotropyOf_sub (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) :
    anisotropyOf M A kB T kr θ r0 I0 M.Dagg -
        anisotropyOf M A kB T kr θ r0 I0 M.Dsol =
      r0 * θ *
          (lifetimeOf M A kB T kr M.Dsol - lifetimeOf M A kB T kr M.Dagg) /
        ((lifetimeOf M A kB T kr M.Dagg + θ) *
          (lifetimeOf M A kB T kr M.Dsol + θ)) := by
  rw [anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dagg,
    anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dsol]
  have hd1 : lifetimeOf M A kB T kr M.Dagg + θ ≠ 0 := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr) M hA hkr M.Dagg
    linarith
  have hd2 : lifetimeOf M A kB T kr M.Dsol + θ ≠ 0 := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr) M hA hkr M.Dsol
    linarith
  field_simp [hd1, hd2]
  ring

/-- **Positive-`r0` direction.**  If `r0 > 0`, the aggregate steady anisotropy
    is at most the solution value under the left-to-lifetime ordering. -/
lemma anisotropyOf_agg_le_sol_of_pos (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    (hkr : 0 < kr) (hθ : 0 < θ) (hI0 : I0 ≠ 0) (hr0 : 0 < r0) :
    anisotropyOf M A kB T kr θ r0 I0 M.Dagg ≤
      anisotropyOf M A kB T kr θ r0 I0 M.Dsol := by
  rw [anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dagg,
    anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dsol]
  have hτ : lifetimeOf M A kB T kr M.Dsol ≤
      lifetimeOf M A kB T kr M.Dagg :=
    lifetime_sol_le_agg M hA hkB hT hkr
  have hnum : 0 ≤ r0 * θ := mul_nonneg (le_of_lt hr0) (le_of_lt hθ)
  have hden_sol : 0 < lifetimeOf M A kB T kr M.Dsol + θ := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr) M hA hkr M.Dsol
    linarith
  have hle : lifetimeOf M A kB T kr M.Dsol + θ ≤
      lifetimeOf M A kB T kr M.Dagg + θ := by
    linarith
  exact div_le_div_of_nonneg_left hnum hden_sol hle

/-- **Negative-`r0` direction.**  If `r0 < 0`, the ordering is reversed:
    the solution steady anisotropy is at most the aggregate value. -/
lemma anisotropyOf_sol_le_agg_of_neg (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    (hkr : 0 < kr) (hθ : 0 < θ) (hI0 : I0 ≠ 0) (hr0 : r0 < 0) :
    anisotropyOf M A kB T kr θ r0 I0 M.Dsol ≤
      anisotropyOf M A kB T kr θ r0 I0 M.Dagg := by
  have hsub := anisotropyOf_sub M (A := A) (kB := kB) (T := T) (kr := kr)
    (θ := θ) (r0 := r0) (I0 := I0) hA hkr hθ hI0
  have hτ : lifetimeOf M A kB T kr M.Dsol ≤
      lifetimeOf M A kB T kr M.Dagg :=
    lifetime_sol_le_agg M hA hkB hT hkr
  have hnum : 0 ≤ r0 * θ *
      (lifetimeOf M A kB T kr M.Dsol - lifetimeOf M A kB T kr M.Dagg) := by
    have h1 : r0 * θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hr0) (le_of_lt hθ)
    have h2 : lifetimeOf M A kB T kr M.Dsol - lifetimeOf M A kB T kr M.Dagg ≤ 0 := by
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hd1 : 0 < lifetimeOf M A kB T kr M.Dagg + θ := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr) M hA hkr M.Dagg
    linarith
  have hd2 : 0 < lifetimeOf M A kB T kr M.Dsol + θ := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr) M hA hkr M.Dsol
    linarith
  have hden : 0 < (lifetimeOf M A kB T kr M.Dagg + θ) *
      (lifetimeOf M A kB T kr M.Dsol + θ) := mul_pos hd1 hd2
  have hnonneg : 0 ≤
      r0 * θ *
          (lifetimeOf M A kB T kr M.Dsol - lifetimeOf M A kB T kr M.Dagg) /
        ((lifetimeOf M A kB T kr M.Dagg + θ) *
          (lifetimeOf M A kB T kr M.Dsol + θ)) :=
    div_nonneg hnum (le_of_lt hden)
  have : 0 ≤ anisotropyOf M A kB T kr θ r0 I0 M.Dagg -
      anisotropyOf M A kB T kr θ r0 I0 M.Dsol := by
    rw [hsub]
    exact hnonneg
  linarith

/-- **Zero-`r0` collapse.**  When `r0 = 0`, the steady anisotropy vanishes at
    every positive lifetime, so it carries no information about `k(D)`. -/
lemma anisotropyOf_eq_zero_of_r0_zero (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (D : Set Q) (hr0 : r0 = 0) :
    anisotropyOf M A kB T kr θ r0 I0 D = 0 := by
  rw [anisotropyOf_eq_perrin M hA hkr hθ hI0 D]
  simp [hr0]


/-- **Reciprocal (Perrin-plot) form at the composite lifetime.**  When `r0 ≠ 0`,
    `1/r̄(D) = (1/r0)(1 + τ(D)/θ)`. -/
lemma anisotropyOf_reciprocal (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (hr0 : r0 ≠ 0) (D : Set Q) :
    1 / anisotropyOf M A kB T kr θ r0 I0 D =
      (1 / r0) * (1 + lifetimeOf M A kB T kr D / θ) := by
  unfold anisotropyOf
  exact ANISO.perrin_reciprocal I0 (lifetimeOf M A kB T kr D) r0 θ
    (lifetimeOf_pos M hA hkr D) hθ hI0 hr0

/-- **Strict distinguishability.**  A strict decrease of the left-hand
    nonradiative rate from solution to aggregate (`k(Dagg) < k(Dsol)`) produces
    a strict lifetime increase and, for `r0 > 0`, a strict decrease of the
    steady-state anisotropy.  Thus the confinement difference is observable in
    `r̄` whenever `r0 ≠ 0`. -/
lemma anisotropyOf_agg_lt_sol_of_pos_of_rate_lt (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (hr0 : 0 < r0)
    (hstrict : RIMCONF.domainRate M A kB T M.Dagg <
      RIMCONF.domainRate M A kB T M.Dsol) :
    anisotropyOf M A kB T kr θ r0 I0 M.Dagg <
      anisotropyOf M A kB T kr θ r0 I0 M.Dsol := by
  have hagg_pos : 0 < kr + RIMCONF.domainRate M A kB T M.Dagg := by
    have hk : 0 ≤ RIMCONF.domainRate M A kB T M.Dagg :=
      domainRate_nonneg (A := A) (kB := kB) (T := T) M hA M.Dagg
    linarith
  have hsum_lt : kr + RIMCONF.domainRate M A kB T M.Dagg <
      kr + RIMCONF.domainRate M A kB T M.Dsol := by
    linarith
  have hτ_lt : lifetimeOf M A kB T kr M.Dsol <
      lifetimeOf M A kB T kr M.Dagg := by
    unfold lifetimeOf totalRate
    exact inv_strictAnti₀ hagg_pos hsum_lt
  rw [anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dagg,
    anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dsol]
  have hden_sol : 0 < lifetimeOf M A kB T kr M.Dsol + θ := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr)
      M hA hkr M.Dsol
    linarith
  have hden_lt : lifetimeOf M A kB T kr M.Dsol + θ <
      lifetimeOf M A kB T kr M.Dagg + θ := by
    linarith
  exact div_lt_div_of_pos_left (mul_pos hr0 hθ) hden_sol hden_lt

/-- If a nonradiative rate difference is strict and `r0 < 0`, the strict
    anisotropy ordering is reversed: `r̄(Dsol) < r̄(Dagg)`. -/
lemma anisotropyOf_sol_lt_agg_of_neg_of_rate_lt (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 : ℝ} (hA : 0 < A) (hkr : 0 < kr) (hθ : 0 < θ)
    (hI0 : I0 ≠ 0) (hr0 : r0 < 0)
    (hstrict : RIMCONF.domainRate M A kB T M.Dagg <
      RIMCONF.domainRate M A kB T M.Dsol) :
    anisotropyOf M A kB T kr θ r0 I0 M.Dsol <
      anisotropyOf M A kB T kr θ r0 I0 M.Dagg := by
  have hagg_pos : 0 < kr + RIMCONF.domainRate M A kB T M.Dagg := by
    have hk : 0 ≤ RIMCONF.domainRate M A kB T M.Dagg :=
      domainRate_nonneg (A := A) (kB := kB) (T := T) M hA M.Dagg
    linarith
  have hsum_lt : kr + RIMCONF.domainRate M A kB T M.Dagg <
      kr + RIMCONF.domainRate M A kB T M.Dsol := by
    linarith
  have hτ_lt : lifetimeOf M A kB T kr M.Dsol <
      lifetimeOf M A kB T kr M.Dagg := by
    unfold lifetimeOf totalRate
    exact inv_strictAnti₀ hagg_pos hsum_lt
  rw [anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dagg,
    anisotropyOf_eq_perrin M hA hkr hθ hI0 M.Dsol]
  have hden_sol : 0 < lifetimeOf M A kB T kr M.Dsol + θ := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr)
      M hA hkr M.Dsol
    linarith
  have hden_agg : 0 < lifetimeOf M A kB T kr M.Dagg + θ := by
    have h := lifetimeOf_pos (A := A) (kB := kB) (T := T) (kr := kr)
      M hA hkr M.Dagg
    linarith
  have hden_lt : lifetimeOf M A kB T kr M.Dsol + θ <
      lifetimeOf M A kB T kr M.Dagg + θ := by
    linarith
  have hneg : r0 * θ < 0 := mul_neg_of_neg_of_pos hr0 hθ
  have hcross : (r0 * θ) * (lifetimeOf M A kB T kr M.Dagg + θ) <
      (r0 * θ) * (lifetimeOf M A kB T kr M.Dsol + θ) :=
    mul_lt_mul_of_neg_left hden_lt hneg
  exact (div_lt_div_iff₀ hden_sol hden_agg).mpr hcross

/-- **Sign of `r0` from the dipole angle.**  `ANISO.r0 β > 0` exactly when
    `cos² β > 1/3`. -/
lemma r0_pos_of_cos_sq_gt {β : ℝ} (h : (1 / 3 : ℝ) < Real.cos β ^ 2) :
    0 < ANISO.r0 β := by
  unfold ANISO.r0
  nlinarith

/-- `ANISO.r0 β < 0` exactly when `cos² β < 1/3`. -/
lemma r0_neg_of_cos_sq_lt {β : ℝ} (h : Real.cos β ^ 2 < (1 / 3 : ℝ)) :
    ANISO.r0 β < 0 := by
  unfold ANISO.r0
  nlinarith

/-- The right-hand fundamental-anisotropy bounds apply in this candidate
    space: `-1/5 ≤ r0 ≤ 2/5`, so both signs and zero are inside the allowed
    range. -/
lemma r0_bounds_reference (β : ℝ) :
    -(1 / 5 : ℝ) ≤ ANISO.r0 β ∧ ANISO.r0 β ≤ 2 / 5 :=
  ANISO.r0_bounds β

/-- **Algebraic coincidence with the left rate law.**  The right-hand Perrin
    relation can be written as the left-hand Arrhenius form
    `r0 * exp(-B_eff/(kB T))` with the effective barrier
    `B_eff = kB T log(1 + τ/θ)`.  This is a reparametrization of the same
    algebraic expression, not a physical identification of an energy barrier;
    it is recorded as an auxiliary observation, not as the main relation. -/
lemma perrin_arrhenius_coincidence (I0 τ r0 θ kB T : ℝ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hI0 : I0 ≠ 0) (hkB : 0 < kB) (hT : 0 < T) :
    ANISO.steadyAnisotropy I0 τ r0 θ =
      RIMCONF.rateConstant r0 kB T
        ((kB * T * Real.log (1 + τ / θ) : ℝ) : WithTop ℝ) := by
  rw [RIMCONF.rateConstant_coe, ANISO.steady_perrin_form I0 τ r0 θ hτ hθ hI0]
  have hx : 0 < 1 + τ / θ := by positivity
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hexp : -(kB * T * Real.log (1 + τ / θ)) / (kB * T) =
      -(Real.log (1 + τ / θ)) := by
    field_simp [ne_of_gt hkT]
  rw [hexp, Real.exp_neg, Real.exp_log hx]
  field_simp [ne_of_gt hx]

/-- **Left-side confinement consequences in the relation package.**  This is
    exactly the left main result `RIMCONF.rimconf_main`: barrier monotonicity
    when `Dagg ∩ C` is nonempty, the path obstruction when it is empty, and the
    rate inequality.  It is inherited without change. -/
lemma leftConfinement [TopologicalSpace Q] (M : RIMCONF.ConfinementModel Q)
    {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    (∀ (_hne : (M.Dagg ∩ M.C).Nonempty),
        RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg) ∧
    (M.Dagg ∩ M.C = ∅ →
        ¬ ∃ γ : ℝ → Q, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧ ∃ t, γ t ∈ M.C) ∧
    RIMCONF.domainRate M A kB T M.Dagg ≤ RIMCONF.domainRate M A kB T M.Dsol :=
  RIMCONF.rimconf_main M hA hkB hT

/-- **Core conditional composition.**  Under the left confinement model, the
    explicit lifetime bridge for both accessible domains, and the right-hand
    Perrin model with positive `θ`, positive `kr`, and `I0 ≠ 0`, the relation
    proves: the left barrier/rate ordering; `τsol ≤ τagg`; Perrin evaluations
    at both composite lifetimes; the sign-dependent anisotropy ordering; the
    zero-`r0` collapse; and the exact difference formula. -/
theorem resultCore (M : RIMCONF.ConfinementModel Q)
    {A kB T kr θ r0 I0 τsol τagg : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T)
    (hkr : 0 < kr) (hθ : 0 < θ) (hI0 : I0 ≠ 0)
    (hτsol : LifetimeBridge M A kB T kr M.Dsol τsol)
    (hτagg : LifetimeBridge M A kB T kr M.Dagg τagg) :
    ((M.Dagg ∩ M.C).Nonempty →
        RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg) ∧
    RIMCONF.domainRate M A kB T M.Dagg ≤ RIMCONF.domainRate M A kB T M.Dsol ∧
    τsol ≤ τagg ∧
    0 < τsol ∧ 0 < τagg ∧
    ANISO.steadyAnisotropy I0 τsol r0 θ = r0 * θ / (τsol + θ) ∧
    ANISO.steadyAnisotropy I0 τagg r0 θ = r0 * θ / (τagg + θ) ∧
    (0 < r0 → ANISO.steadyAnisotropy I0 τagg r0 θ ≤
        ANISO.steadyAnisotropy I0 τsol r0 θ) ∧
    (r0 < 0 → ANISO.steadyAnisotropy I0 τsol r0 θ ≤
        ANISO.steadyAnisotropy I0 τagg r0 θ) ∧
    (r0 = 0 → ANISO.steadyAnisotropy I0 τagg r0 θ = 0 ∧
        ANISO.steadyAnisotropy I0 τsol r0 θ = 0) ∧
    ANISO.steadyAnisotropy I0 τagg r0 θ - ANISO.steadyAnisotropy I0 τsol r0 θ =
      r0 * θ * (τsol - τagg) / ((τagg + θ) * (τsol + θ)) := by
  unfold LifetimeBridge at hτsol hτagg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    exact RIMCONF.barrier_agg_ge_sol M hne
  · exact RIMCONF.rate_agg_le_sol M hA hkB hT
  · rw [hτsol, hτagg]
    exact lifetime_sol_le_agg M hA hkB hT hkr
  · rw [hτsol]
    exact lifetimeOf_pos M hA hkr M.Dsol
  · rw [hτagg]
    exact lifetimeOf_pos M hA hkr M.Dagg
  · rw [hτsol]
    exact ANISO.steady_perrin I0 (lifetimeOf M A kB T kr M.Dsol) r0 θ
      (lifetimeOf_pos M hA hkr M.Dsol) hθ hI0
  · rw [hτagg]
    exact ANISO.steady_perrin I0 (lifetimeOf M A kB T kr M.Dagg) r0 θ
      (lifetimeOf_pos M hA hkr M.Dagg) hθ hI0
  · intro hr0
    have h := anisotropyOf_agg_le_sol_of_pos M hA hkB hT hkr hθ hI0 hr0
    have hagg_eq : anisotropyOf M A kB T kr θ r0 I0 M.Dagg =
        ANISO.steadyAnisotropy I0 τagg r0 θ := by
      unfold anisotropyOf
      rw [← hτagg]
    have hsol_eq : anisotropyOf M A kB T kr θ r0 I0 M.Dsol =
        ANISO.steadyAnisotropy I0 τsol r0 θ := by
      unfold anisotropyOf
      rw [← hτsol]
    rw [← hagg_eq, ← hsol_eq]
    exact h
  · intro hr0
    have h := anisotropyOf_sol_le_agg_of_neg M hA hkB hT hkr hθ hI0 hr0
    have hagg_eq : anisotropyOf M A kB T kr θ r0 I0 M.Dagg =
        ANISO.steadyAnisotropy I0 τagg r0 θ := by
      unfold anisotropyOf
      rw [← hτagg]
    have hsol_eq : anisotropyOf M A kB T kr θ r0 I0 M.Dsol =
        ANISO.steadyAnisotropy I0 τsol r0 θ := by
      unfold anisotropyOf
      rw [← hτsol]
    rw [← hagg_eq, ← hsol_eq]
    exact h
  · intro hr0
    constructor
    · rw [hτagg]
      exact anisotropyOf_eq_zero_of_r0_zero M hA hkr hθ hI0 M.Dagg hr0
    · rw [hτsol]
      exact anisotropyOf_eq_zero_of_r0_zero M hA hkr hθ hI0 M.Dsol hr0
  · rw [hτsol, hτagg]
    exact anisotropyOf_sub M hA hkr hθ hI0

end

end ChemRelation
