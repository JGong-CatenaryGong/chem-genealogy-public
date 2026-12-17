/-
  Bridge lemmas for the relation between TH-000233 (DECAYID) and TH-000239
  (EXCIMERKIN).

  The lemmas establish:
  * the total excited-state population of the right model equals the left
    `DECAYID.trace` at the record `totalOnLeft`;
  * left admissibility of `totalOnLeft` is equivalent to the bridge condition
    `k_D < k_M` (within the positive, nondegenerate parameter domain);
  * the excimer channel alone has a signed ordered two-exponential record whose
    fast amplitude is negative, hence it is never left-admissible;
  * the left trace class and the right total-population traces are mutually
    realizable on the bridge domain.

  本文件给出 TH-000233（DECAYID）与 TH-000239（EXCIMERKIN）之间关系的桥接引理。
  引理建立：右模型总激发态布居在记录 `totalOnLeft` 处等于左 `DECAYID.trace`；
  在正参数非简并域内，`totalOnLeft` 的左可容许性等价于桥条件 `k_D < k_M`；
  单个激基缔合物通道有带符号有序双指数记录且快振幅为负，故永不左可容许；在桥域
  上左轨迹类与右总布居轨迹类可互相实现。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ChemRelation

open DECAYID EXCIMERKIN

noncomputable section

/-- At `k_D < Γ`, the bridge record has fast rate `Γ` and slow rate `k_D`. -/
lemma totalOnLeft_of_fastGamma (r : RightParams) (h : r.kD < gammaOf r) :
    totalOnLeft r =
      { af := r.N0 * (r.kM - r.kD) / (gammaOf r - r.kD)
        as := r.N0 * r.kfM / (gammaOf r - r.kD)
        lf := gammaOf r
        ls := r.kD } := by
  simp [totalOnLeft, h]

/-- At `Γ < k_D`, the bridge record has fast rate `k_D` and slow rate `Γ`. -/
lemma totalOnLeft_of_fastKD (r : RightParams) (h : gammaOf r < r.kD) :
    totalOnLeft r =
      { af := r.N0 * r.kfM / (gammaOf r - r.kD)
        as := r.N0 * (r.kM - r.kD) / (gammaOf r - r.kD)
        lf := r.kD
        ls := gammaOf r } := by
  have hnot : ¬ r.kD < gammaOf r := not_lt.mpr (le_of_lt h)
  simp [totalOnLeft, hnot]

/-- At `k_D < Γ`, the signed excimer record has fast rate `Γ` and slow rate
    `k_D`.
    At `k_D < Γ`，带符号激基缔合物记录的快速率为 `Γ`、慢速率为 `k_D`。 -/
lemma excimerOnLeft_of_fastGamma (r : RightParams) (h : r.kD < gammaOf r) :
    excimerOnLeft r =
      { af := -(r.N0 * r.kfM / (gammaOf r - r.kD))
        as := r.N0 * r.kfM / (gammaOf r - r.kD)
        lf := gammaOf r
        ls := r.kD } := by
  simp [excimerOnLeft, h]

/-- At `Γ < k_D`, the signed excimer record has fast rate `k_D` and slow rate
    `Γ`; its fast amplitude is still `N_0 k_f[M]/(Γ-k_D) < 0`.
    在 `Γ < k_D` 时，带符号激基缔合物记录的快速率为 `k_D`、慢速率为 `Γ`；
    其快振幅仍为 `N_0 k_f[M]/(Γ-k_D) < 0`。 -/
lemma excimerOnLeft_of_fastKD (r : RightParams) (h : gammaOf r < r.kD) :
    excimerOnLeft r =
      { af := r.N0 * r.kfM / (gammaOf r - r.kD)
        as := -(r.N0 * r.kfM / (gammaOf r - r.kD))
        lf := r.kD
        ls := gammaOf r } := by
  have hnot : ¬ r.kD < gammaOf r := not_lt.mpr (le_of_lt h)
  simp [excimerOnLeft, hnot]

/-- **Total-population bridge formula.**  In the nondegenerate branch, the
    total excited-state population `N_M + N_D` is the left ordered
    two-exponential trace at `totalOnLeft`.

    **总布居桥公式。** 在非简并分支，总激发态布居 `N_M + N_D` 等于左有序双指数
    轨迹在 `totalOnLeft` 处的取值。 -/
lemma totalOnLeft_trace (r : RightParams) (hne : gammaOf r ≠ r.kD) (t : ℝ) :
    DECAYID.trace (totalOnLeft r) t = totalExcitedPopulation r t := by
  by_cases h : r.kD < gammaOf r
  · rw [totalOnLeft_of_fastGamma r h]
    have hΔ : EXCIMERKIN.gamma r.kM r.kfM - r.kD ≠ 0 := by
      simpa [gammaOf] using sub_ne_zero.mpr hne
    simp only [DECAYID.trace, totalExcitedPopulation, gammaOf,
      EXCIMERKIN.monomerPopulation, EXCIMERKIN.excimerPopulationNondeg]
    field_simp [hΔ]
    simp only [EXCIMERKIN.gamma]
    ring
  · have hlt : gammaOf r < r.kD := by
      have hle : gammaOf r ≤ r.kD := le_of_not_gt h
      exact lt_of_le_of_ne hle hne
    rw [totalOnLeft_of_fastKD r hlt]
    have hΔ : EXCIMERKIN.gamma r.kM r.kfM - r.kD ≠ 0 := by
      simpa [gammaOf] using sub_ne_zero.mpr hne
    simp only [DECAYID.trace, totalExcitedPopulation, gammaOf,
      EXCIMERKIN.monomerPopulation, EXCIMERKIN.excimerPopulationNondeg]
    field_simp [hΔ]
    simp only [EXCIMERKIN.gamma]
    ring

/-- **Admissibility criterion for the total-population bridge.**  On the
    positive, nondegenerate right-hand domain, the total-population record
    `totalOnLeft r` is left-admissible exactly when `k_D < k_M`.

    **总布居桥的可容许判据。** 在正参数非简并右域上，总布居记录
    `totalOnLeft r` 恰在 `k_D < k_M` 时左可容许。 -/
lemma totalOnLeft_admissible_iff (r : RightParams)
    (hN0 : 0 < r.N0) (_hkM : 0 < r.kM) (hkf : 0 < r.kfM) (hkD : 0 < r.kD)
    (hne : gammaOf r ≠ r.kD) :
    DECAYID.Admissible (totalOnLeft r) ↔ r.kD < r.kM := by
  constructor
  · intro hadm
    by_cases h : r.kD < gammaOf r
    · rw [totalOnLeft_of_fastGamma r h] at hadm
      have hden : 0 < gammaOf r - r.kD := sub_pos.mpr h
      have hprod : 0 < (r.N0 * (r.kM - r.kD) / (gammaOf r - r.kD)) *
          (gammaOf r - r.kD) := mul_pos hadm.1 hden
      have hcancel : (r.N0 * (r.kM - r.kD) / (gammaOf r - r.kD)) *
          (gammaOf r - r.kD) = r.N0 * (r.kM - r.kD) := by
        field_simp [ne_of_gt hden]
      rw [hcancel] at hprod
      nlinarith [hN0, hprod]
    · have hlt : gammaOf r < r.kD := by
        have hle : gammaOf r ≤ r.kD := le_of_not_gt h
        exact lt_of_le_of_ne hle hne
      rw [totalOnLeft_of_fastKD r hlt] at hadm
      have hneg : r.N0 * r.kfM / (gammaOf r - r.kD) < 0 :=
        div_neg_of_pos_of_neg (mul_pos hN0 hkf) (sub_neg.mpr hlt)
      have haf : 0 < r.N0 * r.kfM / (gammaOf r - r.kD) := hadm.1
      exact False.elim ((not_lt_of_ge (le_of_lt hneg)) haf)
  · intro hbridge
    have hΓ : r.kD < gammaOf r := by
      unfold gammaOf EXCIMERKIN.gamma
      linarith
    rw [totalOnLeft_of_fastGamma r hΓ]
    unfold DECAYID.Admissible
    refine ⟨?_, ?_, hkD, hΓ⟩
    · exact div_pos (mul_pos hN0 (sub_pos.mpr hbridge)) (sub_pos.mpr hΓ)
    · exact div_pos (mul_pos hN0 hkf) (sub_pos.mpr hΓ)

/-- **Excimer-channel formula bridge.**  The entire excimer population
    `N_D` is the left trace at the ordered *signed* record `excimerOnLeft`.

    **激基缔合物通道的公式桥。** 整个激基缔合物布居 `N_D` 等于有序*带符号*记录
    `excimerOnLeft` 处的左轨迹。 -/
lemma excimerOnLeft_trace (r : RightParams) (hne : gammaOf r ≠ r.kD) (t : ℝ) :
    DECAYID.trace (excimerOnLeft r) t =
      EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD t := by
  by_cases h : r.kD < gammaOf r
  · rw [excimerOnLeft_of_fastGamma r h]
    have hΔ : EXCIMERKIN.gamma r.kM r.kfM - r.kD ≠ 0 := by
      simpa [gammaOf] using sub_ne_zero.mpr hne
    simp only [DECAYID.trace, EXCIMERKIN.excimerPopulationNondeg, gammaOf]
    field_simp [hΔ]
    simp only [EXCIMERKIN.gamma]
    ring
  · have hlt : gammaOf r < r.kD := by
      have hle : gammaOf r ≤ r.kD := le_of_not_gt h
      exact lt_of_le_of_ne hle hne
    rw [excimerOnLeft_of_fastKD r hlt]
    have hΔ : EXCIMERKIN.gamma r.kM r.kfM - r.kD ≠ 0 := by
      simpa [gammaOf] using sub_ne_zero.mpr hne
    simp only [DECAYID.trace, EXCIMERKIN.excimerPopulationNondeg, gammaOf]
    field_simp [hΔ]
    simp only [EXCIMERKIN.gamma]
    ring

/-- The fast amplitude of the ordered signed excimer record is strictly
    negative.  Thus the right excimer channel never satisfies the left
    positivity premise.

    有序带符号激基缔合物记录的快振幅严格为负。因此右激基缔合物通道永不满足左
    正性前提。 -/
lemma excimerOnLeft_fast_negative (r : RightParams)
    (hN0 : 0 < r.N0) (hkf : 0 < r.kfM) (hne : gammaOf r ≠ r.kD) :
    (excimerOnLeft r).af < 0 := by
  have hC : 0 < r.N0 * r.kfM := mul_pos hN0 hkf
  by_cases h : r.kD < gammaOf r
  · rw [excimerOnLeft_of_fastGamma r h]
    have hpos : 0 < r.N0 * r.kfM / (gammaOf r - r.kD) :=
      div_pos hC (sub_pos.mpr h)
    linarith
  · have hlt : gammaOf r < r.kD := by
      have hle : gammaOf r ≤ r.kD := le_of_not_gt h
      exact lt_of_le_of_ne hle hne
    rw [excimerOnLeft_of_fastKD r hlt]
    exact div_neg_of_pos_of_neg hC (sub_neg.mpr hlt)

/-- The direct excimer channel record is not left-admissible. -/
lemma excimerOnLeft_not_admissible (r : RightParams)
    (hN0 : 0 < r.N0) (hkf : 0 < r.kfM) (hne : gammaOf r ≠ r.kD) :
    ¬ DECAYID.Admissible (excimerOnLeft r) := by
  intro hadm
  have hfast := excimerOnLeft_fast_negative r hN0 hkf hne
  exact (not_lt_of_ge (le_of_lt hadm.1)) hfast

/-- A left-admissible trace has strictly positive initial value. -/
lemma left_trace_zero_pos (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    0 < DECAYID.trace p 0 := by
  simp only [DECAYID.trace, mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith [hp.1, hp.2.1]

/-- **Direct-channel no-go.**  No left-admissible ordered two-exponential
    trace equals the right excimer population on all `t ≥ 0`, because the left
    trace is positive at `t = 0` while the excimer population vanishes there.

    **直接通道禁阻。** 不存在在所有 `t ≥ 0` 上等于右激基缔合物布居的左可容许
    有序双指数轨迹，因为左轨迹在 `t = 0` 为正而激基缔合物布居在该点为 0。 -/
lemma no_left_admissible_eq_excimer (r : RightParams)
    (_hN0 : 0 < r.N0) (_hkf : 0 < r.kfM) (hne : gammaOf r ≠ r.kD) :
    ∀ p : DECAYID.TwoExp, DECAYID.Admissible p →
      ¬ (∀ t : ℝ, 0 ≤ t → DECAYID.trace p t =
        EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD t) := by
  intro p hp h
  have hp0 := left_trace_zero_pos p hp
  have hD0 : EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD 0 = 0 := by
    exact EXCIMERKIN.excimerPopulationNondeg_zero r.N0 r.kM r.kfM r.kD
      (sub_ne_zero.mpr (by simpa [gammaOf] using hne))
  have h0 := h 0 (le_refl 0)
  rw [hD0] at h0
  linarith

/-- The degenerate excimer channel also cannot be a left-admissible trace:
    it vanishes at `t = 0`, whereas a left-admissible trace is positive there.

    简并激基缔合物通道同样不能是左可容许轨迹：它在 `t = 0` 为 0，而左可容许轨迹
    在该点为正。 -/
lemma no_left_admissible_eq_excimerDeg (r : RightParams) :
    ∀ p : DECAYID.TwoExp, DECAYID.Admissible p →
      ¬ (∀ t : ℝ, 0 ≤ t → DECAYID.trace p t =
        EXCIMERKIN.excimerPopulationDeg r.N0 r.kfM (gammaOf r) t) := by
  intro p hp h
  have hp0 := left_trace_zero_pos p hp
  have hD0 : EXCIMERKIN.excimerPopulationDeg r.N0 r.kfM (gammaOf r) 0 = 0 :=
    EXCIMERKIN.excimerPopulationDeg_zero r.N0 r.kfM (gammaOf r)
  have h0 := h 0 (le_refl 0)
  rw [hD0] at h0
  linarith

/-- Positivity of the parameters produced by the inverse bridge. -/
lemma rightOfLeft_positive (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    0 < (rightOfLeft p).N0 ∧ 0 < (rightOfLeft p).kM ∧
      0 < (rightOfLeft p).kfM ∧ 0 < (rightOfLeft p).kD := by
  have hN0 : 0 < p.af + p.as := by linarith [hp.1, hp.2.1]
  have hlf : 0 < p.lf := by linarith [hp.2.2.1, hp.2.2.2]
  have hΔ : 0 < p.lf - p.ls := sub_pos.mpr hp.2.2.2
  refine ⟨hN0, ?_, ?_, hp.2.2.1⟩
  · have hnum : 0 < p.lf * p.af + p.ls * p.as :=
      add_pos (mul_pos hlf hp.1) (mul_pos hp.2.2.1 hp.2.1)
    exact div_pos hnum hN0
  · have hnum : 0 < p.as * (p.lf - p.ls) := mul_pos hp.2.1 hΔ
    exact div_pos hnum hN0

/-- The inverse bridge preserves the formation-enhanced rate: `Γ = λ_f`. -/
lemma rightOfLeft_gamma (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    gammaOf (rightOfLeft p) = p.lf := by
  unfold gammaOf EXCIMERKIN.gamma rightOfLeft
  have hN0 : p.af + p.as ≠ 0 := by linarith [hp.1, hp.2.1]
  field_simp [hN0]
  ring

/-- The inverse bridge satisfies the bridge condition `k_D < k_M`. -/
lemma rightOfLeft_kD_lt_kM (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    (rightOfLeft p).kD < (rightOfLeft p).kM := by
  unfold rightOfLeft
  have hN0 : 0 < p.af + p.as := by linarith [hp.1, hp.2.1]
  have hΔ : 0 < p.lf - p.ls := sub_pos.mpr hp.2.2.2
  have hdiff : (p.lf * p.af + p.ls * p.as) / (p.af + p.as) - p.ls =
      p.af * (p.lf - p.ls) / (p.af + p.as) := by
    field_simp [ne_of_gt hN0]
    ring
  have hpos : 0 < p.af * (p.lf - p.ls) / (p.af + p.as) :=
    div_pos (mul_pos hp.1 hΔ) hN0
  linarith

/-- The composition `totalOnLeft ∘ rightOfLeft` is the identity on
    left-admissible ordered two-exponential records.

    在左可容许有序双指数记录上，`totalOnLeft ∘ rightOfLeft` 是恒等映射。 -/
lemma rightOfLeft_totalOnLeft (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    totalOnLeft (rightOfLeft p) = p := by
  have hN0 : 0 < p.af + p.as := by linarith [hp.1, hp.2.1]
  have hΔ : 0 < p.lf - p.ls := sub_pos.mpr hp.2.2.2
  have hΓ : (rightOfLeft p).kD < gammaOf (rightOfLeft p) := by
    rw [rightOfLeft_gamma p hp]
    exact hp.2.2.2
  rw [totalOnLeft_of_fastGamma (rightOfLeft p) hΓ]
  have hN0ne : p.af + p.as ≠ 0 := ne_of_gt hN0
  have hΔne : p.lf - p.ls ≠ 0 := ne_of_gt hΔ
  apply DECAYID.TwoExp.ext
  · rw [rightOfLeft_gamma p hp]
    simp only [rightOfLeft]
    field_simp [hN0ne, hΔne]
    ring
  · rw [rightOfLeft_gamma p hp]
    simp only [rightOfLeft]
    field_simp [hN0ne, hΔne]
  · exact rightOfLeft_gamma p hp
  · rfl

/-- The total excited population of the inverse-bridge right model equals the
    original left-admissible trace.

    逆桥右模型的总激发态布居等于原左可容许轨迹。 -/
lemma rightOfLeft_total_trace (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p)
    (t : ℝ) :
    totalExcitedPopulation (rightOfLeft p) t = DECAYID.trace p t := by
  have hne : gammaOf (rightOfLeft p) ≠ (rightOfLeft p).kD := by
    rw [rightOfLeft_gamma p hp]
    exact ne_of_gt hp.2.2.2
  rw [← totalOnLeft_trace (rightOfLeft p) hne t, rightOfLeft_totalOnLeft p hp]

/-- Every left-admissible ordered two-exponential trace is realized as the total
    excited-state population of a positive right-hand two-state model satisfying
    the bridge condition `k_D < k_M`.

    每个左可容许有序双指数轨迹都可实现为满足桥条件 `k_D < k_M` 的正参数右工件
    两态模型的总激发态布居。 -/
lemma left_realized_by_right (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    ∃ r : RightParams,
      0 < r.N0 ∧ 0 < r.kM ∧ 0 < r.kfM ∧ 0 < r.kD ∧
      gammaOf r ≠ r.kD ∧ r.kD < r.kM ∧
      (∀ t : ℝ, totalExcitedPopulation r t = DECAYID.trace p t) ∧
      totalOnLeft r = p := by
  refine ⟨rightOfLeft p, (rightOfLeft_positive p hp).1,
    (rightOfLeft_positive p hp).2.1, (rightOfLeft_positive p hp).2.2.1,
    (rightOfLeft_positive p hp).2.2.2, ?_, rightOfLeft_kD_lt_kM p hp, ?_, ?_⟩
  · rw [rightOfLeft_gamma p hp]
    exact ne_of_gt hp.2.2.2
  · intro t
    exact rightOfLeft_total_trace p hp t
  · exact rightOfLeft_totalOnLeft p hp

/-- **Uniqueness composition on the total-population bridge.**  Under
    `k_D < k_M`, the total population of the right model is left-admissible and
    any left-admissible ordered two-exponential representation of the same
    total trace equals `totalOnLeft r`.  This is the direct application of the
    left theorem `DECAYID.main_uniqueness`.

    **总布居桥上的唯一性组合。** 在 `k_D < k_M` 下，右模型总布居左可容许，且同一
    总轨迹的任一左可容许有序双指数表示都等于 `totalOnLeft r`。这是左定理
    `DECAYID.main_uniqueness` 的直接应用。 -/
lemma totalOnLeft_unique (r : RightParams)
    (hN0 : 0 < r.N0) (hkM : 0 < r.kM) (hkf : 0 < r.kfM) (hkD : 0 < r.kD)
    (hne : gammaOf r ≠ r.kD) (hbridge : r.kD < r.kM)
    (q : DECAYID.TwoExp) (hq : DECAYID.Admissible q)
    (hq_trace : ∀ t : ℝ, 0 ≤ t → DECAYID.trace q t = totalExcitedPopulation r t) :
    q = totalOnLeft r := by
  have hleft : DECAYID.Admissible (totalOnLeft r) :=
    (totalOnLeft_admissible_iff r hN0 hkM hkf hkD hne).mpr hbridge
  have htrace : ∀ t : ℝ, 0 ≤ t → DECAYID.trace q t = DECAYID.trace (totalOnLeft r) t := by
    intro t ht
    rw [totalOnLeft_trace r hne t]
    exact hq_trace t ht
  exact DECAYID.main_uniqueness hq hleft htrace

/-- A left-admissible ideal trace has strictly negative initial derivative. -/
lemma left_trace_deriv_zero_neg (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    deriv (DECAYID.trace p) 0 < 0 := by
  rw [DECAYID.deriv_trace]
  have hlf : 0 < p.lf := lt_trans hp.2.2.1 hp.2.2.2
  have hsum : 0 < p.af * p.lf * Real.exp (-(p.lf * 0)) +
      p.as * p.ls * Real.exp (-(p.ls * 0)) := by
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact add_pos (mul_pos hp.1 hlf) (mul_pos hp.2.1 hp.2.2.1)
  linarith

/-- The right excimer channel has strictly positive initial derivative. -/
lemma right_excimer_deriv_zero_pos (r : RightParams)
    (hN0 : 0 < r.N0) (hkf : 0 < r.kfM) (hne : gammaOf r ≠ r.kD) :
    0 < deriv (EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD) 0 := by
  have h := EXCIMERKIN.excimer_initial_slope_positive_nondegenerate
    (N0 := r.N0) (kM := r.kM) (kfM := r.kfM) (kD := r.kD) hN0 hkf
    (by simpa [gammaOf] using hne)
  simpa using h
