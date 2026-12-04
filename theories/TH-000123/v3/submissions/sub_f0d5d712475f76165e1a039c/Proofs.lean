/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Proofs module.

  Technical lemmas used by `Statements.lean`:

  * `entropyTerm_mul`, `entropyTerm_le_one_sub_self`, `entropyTerm_lt_one_sub_self`
    are the structural inequalities for `-x log x` (Gibbs' inequality in
    summand form).
  * `sum_entropyTerm_eq` is the scaling identity
    `∑ -Ωp_i log(Ωp_i) = Ω ∑ -p_i log p_i + log Ω · ∑ p_i` used to convert the
    summand inequality into the maximum-entropy bound.
  * `sum_entropyTerm_le_log`, `sum_entropyTerm_lt_log`,
    `sum_entropyTerm_eq_log_iff` are the maximum, strict-maximum, and uniqueness
    statements at the level of `S_G / k_B`.
  * `entropyTerm_mix` is the pointwise concavity of `-x log x` obtained from
    `Real.concaveOn_negMulLog`.

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，证明模块。

  `Statements.lean` 所用的技术引理：

  * `entropyTerm_mul`、`entropyTerm_le_one_sub_self`、`entropyTerm_lt_one_sub_self`
    是 `-x log x` 的结构不等式（逐项形式的 Gibbs 不等式）。
  * `sum_entropyTerm_eq` 是标度恒等式
    `∑ -Ωp_i log(Ωp_i) = Ω ∑ -p_i log p_i + log Ω · ∑ p_i`，用于把逐项不等式
    转成最大熵界。
  * `sum_entropyTerm_le_log`、`sum_entropyTerm_lt_log`、`sum_entropyTerm_eq_log_iff`
    分别是 `S_G / k_B` 层面的最大值、严格最大值与唯一性陈述。
  * `entropyTerm_mix` 是由 `Real.concaveOn_negMulLog` 得到的 `-x log x` 的逐点凹性。
-/
import Definitions

open scoped BigOperators

namespace Boltz

variable {ι : Type*} [Fintype ι]

/-! ### Summand-level facts for `-x log x` -/

/-- `-x log x ≥ 0` on `[0,1]`. -/
lemma entropyTerm_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ entropyTerm x :=
  Real.negMulLog_nonneg h0 h1

/-- Multiplicativity identity `-(xy) log(xy) = y(-x log x) + x(-y log y)`.

This identity is the algebraic core of the scaling argument: it holds for all
real `x`, `y`, including `0`, thanks to the `0 log 0 = 0` convention.
-/
lemma entropyTerm_mul (x y : ℝ) : entropyTerm (x * y) = y * entropyTerm x + x * entropyTerm y :=
  Real.negMulLog_mul x y

/-- Gibbs' inequality in summand form: `-x log x ≤ 1 - x` for `x ≥ 0`. -/
lemma entropyTerm_le_one_sub_self {x : ℝ} (h0 : 0 ≤ x) : entropyTerm x ≤ 1 - x :=
  Real.negMulLog_le_one_sub_self h0

/-- Strict Gibbs' inequality in summand form: `-x log x < 1 - x` for `x ≥ 0`, `x ≠ 1`. -/
lemma entropyTerm_lt_one_sub_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≠ 1) :
    entropyTerm x < 1 - x :=
  Real.negMulLog_lt_one_sub_self h0 h1

/-- Equality case of Gibbs' inequality: `-x log x = 1 - x` holds exactly at `x = 1`. -/
lemma entropyTerm_eq_one_sub_self_iff {x : ℝ} (h0 : 0 ≤ x) :
    entropyTerm x = 1 - x ↔ x = 1 := by
  constructor
  · intro h
    by_contra hx
    exact absurd h (ne_of_lt (entropyTerm_lt_one_sub_self h0 hx))
  · rintro rfl
    simp [entropyTerm]

/-- Value at the reciprocal: `-(1/x) log(1/x) = (1/x) log x` for `x > 0`. -/
lemma entropyTerm_inv {x : ℝ} (_hx : 0 < x) :
    entropyTerm x⁻¹ = x⁻¹ * Real.log x := by
  unfold entropyTerm
  rw [Real.negMulLog_def]
  simp only
  rw [Real.log_inv]
  ring

/-- Pointwise concavity of `-x log x` on `[0, ∞)`. -/
lemma entropyTerm_mix {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * entropyTerm x + (1 - a) * entropyTerm y ≤
      entropyTerm (a * x + (1 - a) * y) := by
  have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    ha0 (by linarith : 0 ≤ 1 - a) (by ring : a + (1 - a) = 1)
  simpa [entropyTerm, smul_eq_mul] using h

/-! ### Scaling identity for a finite sum -/

/-- The microstate count `Ω` is nonnegative. -/
lemma stateCount_nonneg : 0 ≤ stateCount ι := by
  rw [stateCount]
  positivity

/-- The microstate count `Ω` is positive for a nonempty state space. -/
lemma stateCount_pos [Nonempty ι] : 0 < stateCount ι := by
  rw [stateCount]
  exact_mod_cast Fintype.card_pos

/-- Sum of a constant over a finite type. -/
lemma sum_const_univ (c : ℝ) : ∑ _i : ι, c = stateCount ι * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stateCount]

/-- Scaling identity for the Gibbs entropy sum:
`∑_i (-Ω p_i log(Ω p_i)) = Ω (∑_i -p_i log p_i) + (-Ω log Ω) (∑_i p_i)`.
-/
lemma sum_entropyTerm_eq (Ω : ℝ) (p : ι → ℝ) :
    ∑ i, entropyTerm (Ω * p i) =
      Ω * (∑ i, entropyTerm (p i)) + entropyTerm Ω * ∑ i, p i := by
  have hterm : ∀ i, entropyTerm (Ω * p i) = p i * entropyTerm Ω + Ω * entropyTerm (p i) := by
    intro i
    rw [entropyTerm_mul]
  calc ∑ i, entropyTerm (Ω * p i)
      = ∑ i, (p i * entropyTerm Ω + Ω * entropyTerm (p i)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i, p i * entropyTerm Ω) + ∑ i, (Ω * entropyTerm (p i)) :=
        Finset.sum_add_distrib
    _ = (∑ i, p i) * entropyTerm Ω + Ω * (∑ i, entropyTerm (p i)) := by
        rw [Finset.sum_mul]
        rw [Finset.mul_sum]
    _ = Ω * (∑ i, entropyTerm (p i)) + entropyTerm Ω * ∑ i, p i := by
        ring

/-- The total Gibbs-inequality slack vanishes:
`∑_i (1 - Ω p_i) = 0` for a normalized distribution.
-/
lemma sum_one_sub_mul (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, (1 - stateCount ι * p i) = 0 := by
  have h1 : ∑ i, stateCount ι * p i = stateCount ι := by
    rw [← Finset.mul_sum, hsum, mul_one]
  rw [Finset.sum_sub_distrib, h1, sum_const_univ, mul_one, sub_self]

/-! ### The maximum-entropy bound -/

/-- Maximum-entropy bound at the level of `S_G / k_B`:
for any normalized distribution on a nonempty finite state space,
`∑_i -p_i log p_i ≤ log Ω`.
-/
theorem sum_entropyTerm_le_log [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, entropyTerm (p i) ≤ Real.log (stateCount ι) := by
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hpt : ∀ i, 0 ≤ stateCount ι * p i := fun i =>
    mul_nonneg (le_of_lt hΩ) (hp i)
  have hle : ∑ i, entropyTerm (stateCount ι * p i) ≤ ∑ i, (1 - stateCount ι * p i) :=
    Finset.sum_le_sum fun i _ => entropyTerm_le_one_sub_self (hpt i)
  rw [sum_one_sub_mul p hsum] at hle
  have hkey :
      stateCount ι * (∑ i, entropyTerm (p i)) + entropyTerm (stateCount ι) * ∑ i, p i ≤ 0 := by
    rw [← sum_entropyTerm_eq]
    exact hle
  rw [hsum, mul_one] at hkey
  have hlog : entropyTerm (stateCount ι) = -(stateCount ι * Real.log (stateCount ι)) := by
    unfold entropyTerm
    rw [Real.negMulLog_def]
    ring
  rw [hlog] at hkey
  have hS : (∑ i, entropyTerm (p i)) * stateCount ι ≤ Real.log (stateCount ι) * stateCount ι := by
    linarith
  exact le_of_mul_le_mul_right hS hΩ

/-- Strict form: if some state has `p_i ≠ 1/Ω`, the bound is strict. -/
theorem sum_entropyTerm_lt_log [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hne : ∃ i, p i ≠ (stateCount ι)⁻¹) :
    ∑ i, entropyTerm (p i) < Real.log (stateCount ι) := by
  obtain ⟨j, hj⟩ := hne
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hΩne : stateCount ι ≠ 0 := ne_of_gt hΩ
  have hpt : ∀ i, 0 ≤ stateCount ι * p i := fun i =>
    mul_nonneg (le_of_lt hΩ) (hp i)
  have hne1 : stateCount ι * p j ≠ 1 := by
    intro h
    have h' : (stateCount ι)⁻¹ * (stateCount ι * p j) = (stateCount ι)⁻¹ * 1 := by rw [h]
    rw [← mul_assoc, inv_mul_cancel₀ hΩne, one_mul, mul_one] at h'
    exact hj h'
  have hle : ∑ i, entropyTerm (stateCount ι * p i) ≤ ∑ i, (1 - stateCount ι * p i) :=
    Finset.sum_le_sum fun i _ => entropyTerm_le_one_sub_self (hpt i)
  have hlt : ∑ i, entropyTerm (stateCount ι * p i) < ∑ i, (1 - stateCount ι * p i) := by
    refine Finset.sum_lt_sum (fun i _ => entropyTerm_le_one_sub_self (hpt i))
      ⟨j, Finset.mem_univ j, entropyTerm_lt_one_sub_self (hpt j) hne1⟩
  rw [sum_one_sub_mul p hsum] at hlt
  have hkey :
      stateCount ι * (∑ i, entropyTerm (p i)) + entropyTerm (stateCount ι) * ∑ i, p i < 0 := by
    rw [← sum_entropyTerm_eq]
    exact hlt
  rw [hsum, mul_one] at hkey
  have hlog : entropyTerm (stateCount ι) = -(stateCount ι * Real.log (stateCount ι)) := by
    unfold entropyTerm
    rw [Real.negMulLog_def]
    ring
  rw [hlog] at hkey
  have hS : (∑ i, entropyTerm (p i)) * stateCount ι < Real.log (stateCount ι) * stateCount ι := by
    linarith
  exact lt_of_mul_lt_mul_right hS hΩ.le

/-! ### Equality case: uniqueness of the uniform maximizer -/

/-- Each summand-deficit is nonnegative. -/
lemma entropyDeficit_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    0 ≤ entropyDeficit p i := by
  have hpt : 0 ≤ stateCount ι * p i := mul_nonneg stateCount_nonneg (hp i)
  have h := entropyTerm_le_one_sub_self hpt
  unfold entropyDeficit
  exact sub_nonneg.mpr h

/-- The sum of all summand-deficits equals `-∑_i (-Ω p_i log(Ω p_i))`. -/
lemma sum_entropyDeficit (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, entropyDeficit p i = -∑ i, entropyTerm (stateCount ι * p i) := by
  have h1 : ∑ i, (1 - stateCount ι * p i) = 0 := sum_one_sub_mul p hsum
  unfold entropyDeficit
  rw [Finset.sum_sub_distrib, h1, zero_sub]

/-- Uniqueness at the level of `S_G / k_B`: equality in the maximum-entropy bound
forces the uniform distribution.
-/
theorem sum_entropyTerm_eq_log_iff [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (∑ i, entropyTerm (p i) = Real.log (stateCount ι)) ↔
      ∀ i, p i = (stateCount ι)⁻¹ := by
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hΩne : stateCount ι ≠ 0 := ne_of_gt hΩ
  constructor
  · intro h
    have hlog : entropyTerm (stateCount ι) = -(stateCount ι * Real.log (stateCount ι)) := by
      unfold entropyTerm
      rw [Real.negMulLog_def]
      ring
    have hzero : ∑ i, entropyTerm (stateCount ι * p i) = 0 := by
      rw [sum_entropyTerm_eq, hsum, mul_one, h, hlog]
      ring
    have hdefzero : ∑ i, entropyDeficit p i = 0 := by
      rw [sum_entropyDeficit p hsum, hzero, neg_zero]
    have hall : ∀ i ∈ (Finset.univ : Finset ι), entropyDeficit p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => entropyDeficit_nonneg hp i)).mp hdefzero
    intro i
    have hi : entropyTerm (stateCount ι * p i) = 1 - stateCount ι * p i := by
      have h := hall i (Finset.mem_univ i)
      unfold entropyDeficit at h
      linarith
    have hpt : 0 ≤ stateCount ι * p i := mul_nonneg (le_of_lt hΩ) (hp i)
    have h1 : stateCount ι * p i = 1 := (entropyTerm_eq_one_sub_self_iff hpt).mp hi
    have h2 : (stateCount ι)⁻¹ * (stateCount ι * p i) = (stateCount ι)⁻¹ * 1 := by rw [h1]
    rw [← mul_assoc, inv_mul_cancel₀ hΩne, one_mul, mul_one] at h2
    exact h2
  · intro huni
    have hterm : ∀ i, entropyTerm (p i) = (stateCount ι)⁻¹ * Real.log (stateCount ι) := by
      intro i
      rw [huni i]
      exact entropyTerm_inv hΩ
    calc ∑ i, entropyTerm (p i)
        = ∑ _i : ι, ((stateCount ι)⁻¹ * Real.log (stateCount ι)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = stateCount ι * ((stateCount ι)⁻¹ * Real.log (stateCount ι)) := sum_const_univ _
      _ = Real.log (stateCount ι) := by
          field_simp

end Boltz
