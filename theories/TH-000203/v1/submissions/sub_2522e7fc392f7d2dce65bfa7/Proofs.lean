/-
  TH-000203 — Second-Order Integrated Rate Law and Half-Life (SECONDORDER)

  Proofs module.

  The central calculation differentiates $1/C(t)-kt$.  The differential
  equation and $C(t)\ne0$ make its derivative zero on $[0,t]$; the mean-value
  theorem therefore gives the reciprocal integrated law.  Algebra then gives
  the closed form, and substitution gives both the initial and local
  half-lives.  Monotonicity of the local half-life follows from its explicit
  affine-over-constant formula.

  理论卡编号 TH-000203 —— 二阶积分速率方程与半衰期（SECONDORDER），证明模块。

  核心计算对 $1/C(t)-kt$ 求导。由微分方程及 $C(t)\ne0$，该导数在 $[0,t]$
  上为零；中值定理遂给出倒数积分方程。代数整理得到闭式解，代入分别得到
  初始半衰期与任意时刻起的局部半衰期。局部半衰期的单调性由其显式
  “一次式除以正常数”公式得出。
-/

import Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1000000

noncomputable section

namespace SECONDORDER

open Set

/-- Positivity of the initial concentration follows from the card's initial
    condition and positivity of the trajectory; it is not an extra premise. -/
lemma C0_pos (M : SecondOrderLoss) : 0 < M.C0 := by
  rw [← M.initial]
  exact M.conc_pos 0 le_rfl

lemma conc_ne_zero (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) : M.conc t ≠ 0 :=
  ne_of_gt (M.conc_pos t ht)

/-- The denominator in the integrated solution is strictly positive for every
    nonnegative time. -/
lemma denominator_pos (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + M.k * M.C0 * t := by
  have hkC0 : 0 < M.k * M.C0 := mul_pos M.k_pos (C0_pos M)
  positivity

lemma solution_pos (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    0 < M.solution t := by
  unfold SecondOrderLoss.solution
  exact div_pos (C0_pos M) (denominator_pos M ht)

@[simp]
lemma reciprocal_zero (M : SecondOrderLoss) : M.reciprocal 0 = 1 / M.C0 := by
  simp [SecondOrderLoss.reciprocal, M.initial]

/-- Differentiating the reciprocal and subtracting $kt$ gives derivative zero. -/
lemma hasDerivAt_reciprocal_sub (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x => 1 / M.conc x - M.k * x) 0 t := by
  have hne : M.conc t ≠ 0 := conc_ne_zero M ht
  have hinv : HasDerivAt (fun x => 1 / M.conc x)
      (-(-M.k * M.conc t ^ 2) / M.conc t ^ 2) t := by
    convert (M.ode t ht).inv hne using 1
    ext x
    simp only [one_div, Pi.inv_apply]
  have hsub := hinv.sub (hasDerivAt_const_mul M.k)
  have hzero : -(-M.k * M.conc t ^ 2) / M.conc t ^ 2 - M.k = 0 := by
    have hsq : M.conc t ^ 2 ≠ 0 := pow_ne_zero 2 hne
    field_simp [hsq]
    ring
  convert hsub using 1
  exact hzero.symm

/-- Reciprocal integrated rate law, derived from the ODE rather than assumed. -/
lemma reciprocal_law_aux (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    1 / M.conc t - 1 / M.C0 = M.k * t := by
  let f : ℝ → ℝ := fun x => 1 / M.conc x - M.k * x
  have hcont : ContinuousOn f (Icc 0 t) := by
    intro x hx
    exact ((hasDerivAt_reciprocal_sub M hx.1).continuousAt.continuousWithinAt).mono
      (subset_univ _)
  have hright : ∀ x ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici x) x := by
    intro x hx
    exact (hasDerivAt_reciprocal_sub M hx.1).hasDerivWithinAt.mono (subset_univ _)
  have hc := constant_of_has_deriv_right_zero hcont hright t (right_mem_Icc.mpr ht)
  have h0 : f 0 = 1 / M.C0 := by
    simp [f, M.initial]
  rw [h0] at hc
  dsimp [f] at hc
  linarith

/-- Closed-form solution obtained by solving the reciprocal identity. -/
lemma solution_eq_aux (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    M.conc t = M.solution t := by
  have hrec := reciprocal_law_aux M ht
  have hCne : M.conc t ≠ 0 := conc_ne_zero M ht
  have hC0ne : M.C0 ≠ 0 := ne_of_gt (C0_pos M)
  have hd : 1 + M.k * M.C0 * t ≠ 0 := ne_of_gt (denominator_pos M ht)
  unfold SecondOrderLoss.solution
  apply (eq_div_iff hd).2
  field_simp [hCne, hC0ne] at hrec
  nlinarith [hrec]

lemma halfLife_pos (M : SecondOrderLoss) : 0 < M.halfLife := by
  unfold SecondOrderLoss.halfLife
  exact div_pos zero_lt_one (mul_pos M.k_pos (C0_pos M))

lemma halfLife_mul_aux (M : SecondOrderLoss) : M.halfLife * (M.k * M.C0) = 1 := by
  unfold SecondOrderLoss.halfLife
  exact one_div_mul_cancel (ne_of_gt (mul_pos M.k_pos (C0_pos M)))

/-- The initial half-life is attained by the integrated trajectory. -/
lemma solution_at_halfLife_aux (M : SecondOrderLoss) :
    M.conc M.halfLife = M.C0 / 2 := by
  rw [solution_eq_aux M (halfLife_pos M).le]
  unfold SecondOrderLoss.halfLife SecondOrderLoss.solution
  have hk : M.k ≠ 0 := ne_of_gt M.k_pos
  have hC0 : M.C0 ≠ 0 := ne_of_gt (C0_pos M)
  field_simp [hk, hC0]
  ring

lemma halfLifeFrom_pos (M : SecondOrderLoss) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    0 < M.halfLifeFrom t0 := by
  unfold SecondOrderLoss.halfLifeFrom
  exact div_pos zero_lt_one (mul_pos M.k_pos (M.conc_pos t0 ht0))

/-- Adding $1/[kC(t_0)]$ halves the concentration at any nonnegative $t_0$. -/
lemma local_half_life_aux (M : SecondOrderLoss) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    M.conc (t0 + M.halfLifeFrom t0) = M.conc t0 / 2 := by
  have ht' : 0 ≤ t0 + M.halfLifeFrom t0 :=
    add_nonneg ht0 (halfLifeFrom_pos M ht0).le
  have hrec := reciprocal_law_aux M ht'
  have hrec0 := reciprocal_law_aux M ht0
  have hk : M.k ≠ 0 := ne_of_gt M.k_pos
  have hc : M.conc t0 ≠ 0 := conc_ne_zero M ht0
  have hkdt : M.k * M.halfLifeFrom t0 = 1 / M.conc t0 := by
    unfold SecondOrderLoss.halfLifeFrom
    field_simp [hk, hc]
  have hdiff : 1 / M.conc (t0 + M.halfLifeFrom t0) - 1 / M.conc t0 =
      M.k * M.halfLifeFrom t0 := by
    rw [mul_add] at hrec
    linarith
  rw [hkdt] at hdiff
  have hnew : 1 / M.conc (t0 + M.halfLifeFrom t0) = 2 * (1 / M.conc t0) := by
    linarith
  have hCnew : M.conc (t0 + M.halfLifeFrom t0) ≠ 0 := conc_ne_zero M ht'
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [hCnew, hc] at hnew
  nlinarith [hnew]

/-- Explicit affine-over-constant formula for the local half-life. -/
lemma halfLifeFrom_eq_aux (M : SecondOrderLoss) {t : ℝ} (ht : 0 ≤ t) :
    M.halfLifeFrom t = (1 + M.k * M.C0 * t) / (M.k * M.C0) := by
  rw [SecondOrderLoss.halfLifeFrom, solution_eq_aux M ht]
  unfold SecondOrderLoss.solution
  have hk : M.k ≠ 0 := ne_of_gt M.k_pos
  have hC0 : M.C0 ≠ 0 := ne_of_gt (C0_pos M)
  have hd : 1 + M.k * M.C0 * t ≠ 0 := ne_of_gt (denominator_pos M ht)
  field_simp [hk, hC0, hd]

lemma halfLifeFrom_mono_aux (M : SecondOrderLoss) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) : M.halfLifeFrom t ≤ M.halfLifeFrom s := by
  have hs : 0 ≤ s := le_trans ht hts
  rw [halfLifeFrom_eq_aux M ht, halfLifeFrom_eq_aux M hs]
  apply div_le_div_of_nonneg_right _ (mul_pos M.k_pos (C0_pos M)).le
  have hmul := mul_le_mul_of_nonneg_left hts (le_of_lt (mul_pos M.k_pos (C0_pos M)))
  linarith

lemma halfLifeFrom_strictMono_aux (M : SecondOrderLoss) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t < s) : M.halfLifeFrom t < M.halfLifeFrom s := by
  have hs : 0 ≤ s := le_trans ht hts.le
  rw [halfLifeFrom_eq_aux M ht, halfLifeFrom_eq_aux M hs]
  apply div_lt_div_of_pos_right _ (mul_pos M.k_pos (C0_pos M))
  have hmul := mul_lt_mul_of_pos_left hts (mul_pos M.k_pos (C0_pos M))
  linarith

@[simp]
lemma halfLifeFrom_zero (M : SecondOrderLoss) : M.halfLifeFrom 0 = M.halfLife := by
  simp [SecondOrderLoss.halfLifeFrom, SecondOrderLoss.halfLife, M.initial]

/-- After any positive elapsed time, the next half-life is strictly longer
    than the initial half-life. -/
lemma halfLife_lt_halfLifeFrom_of_pos_aux (M : SecondOrderLoss) {t : ℝ} (ht : 0 < t) :
    M.halfLife < M.halfLifeFrom t := by
  have h := halfLifeFrom_strictMono_aux M (t := 0) (s := t) le_rfl ht
  simpa only [halfLifeFrom_zero] using h

/-- Nonvacuity check: a concrete model with $k=2$ and $C_0=3$ has initial
    half-life $1/6$, at which its concentration is $3/2$. -/
lemma explicit_halfLife_value :
    (explicitLoss 2 3 (by norm_num) (by norm_num)).conc
      ((explicitLoss 2 3 (by norm_num) (by norm_num)).halfLife) = 3 / 2 := by
  simpa [SecondOrderLoss.halfLife, explicitLoss] using
    solution_at_halfLife_aux (explicitLoss 2 3 (by norm_num) (by norm_num))

/-- Nonvacuity check: the same concrete model satisfies the reciprocal law
    with the non-unit value $2$ at time $1$. -/
lemma explicit_reciprocal_value :
    1 / (explicitLoss 2 3 (by norm_num) (by norm_num)).conc 1 - 1 / 3 = 2 := by
  have h := reciprocal_law_aux (explicitLoss 2 3 (by norm_num) (by norm_num))
    (t := 1) (by norm_num)
  norm_num [explicitLoss, explicitConcentration] at h ⊢

end SECONDORDER
