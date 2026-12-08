/-
  Rouse Normal Modes — exact mode amplitudes.
  Rouse 简正模 — 精确模式振幅。

  Decomposes the min-kernel covariance, evaluates the finite Gaussian-chain
  quadratic form by a tail sum, and proves
  `⟨|X_p|²⟩ = b² / (4 sin²(pπ/2N))` for `1 ≤ p ≤ N-1`.
  分解 min 核协方差，用尾和计算有限高斯链二次型，并证明
  `⟨|X_p|²⟩ = b² / (4 sin²(pπ/2N))`（`1 ≤ p ≤ N-1`）。
-/
import Proofs.Orthogonality

open Finset
open scoped BigOperators

namespace Rouse

noncomputable section

/-! ### The min-kernel decomposition / min 核分解 -/

lemma min_eq_sum_indicator (N i j : ℕ) (hi : i < N) (hj : j < N) :
    ((min (i + 1) (j + 1) : ℕ) : ℝ) =
      ∑ m ∈ range N, (if m ≤ i then (1 : ℝ) else 0) * (if m ≤ j then (1 : ℝ) else 0) := by
  have hmin : min (i + 1) (j + 1) = min i j + 1 := by omega
  have hfilter : (range N).filter (fun m => m ≤ i ∧ m ≤ j) = range (min i j + 1) := by
    ext m
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hmN, hmi, hmj⟩
      omega
    · intro hm
      have hle : m ≤ min i j := by omega
      omega
  have hcard : ((range N).filter (fun m => m ≤ i ∧ m ≤ j)).card = min i j + 1 := by
    rw [hfilter, card_range]
  rw [hmin, ← hcard, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h1 : m ≤ i <;> by_cases h2 : m ≤ j <;> simp [h1, h2]

lemma triple_sum_factor (N : ℕ) (f g : ℕ → ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ m ∈ range N, f i m * g j m) =
      ∑ m ∈ range N, (∑ i ∈ range N, f i m) * (∑ j ∈ range N, g j m) := by
  calc
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ m ∈ range N, f i m * g j m)
        = ∑ i ∈ range N, ∑ m ∈ range N, ∑ j ∈ range N, f i m * g j m := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
    _ = ∑ m ∈ range N, ∑ i ∈ range N, ∑ j ∈ range N, f i m * g j m := by
          rw [Finset.sum_comm]
    _ = ∑ m ∈ range N, (∑ i ∈ range N, f i m) * (∑ j ∈ range N, g j m) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.sum_mul_sum]

lemma covariance_quadform (N : ℕ) (b : ℝ) (p : ℕ) (hN : 0 < N) :
    (∑ i ∈ range N, ∑ j ∈ range N,
        cosKernel N p i * cosKernel N p j * gaussianCovariance b N i j) =
      b ^ 2 * ∑ m ∈ range N,
        (∑ i ∈ range N, cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) ^ 2 := by
  have hstep : ∀ i ∈ range N, ∀ j ∈ range N,
      gaussianCovariance b N i j =
        b ^ 2 * ∑ m ∈ range N,
          (if m ≤ i then (1 : ℝ) else 0) * (if m ≤ j then (1 : ℝ) else 0) := by
    intro i hi j hj
    unfold gaussianCovariance
    rw [min_eq_sum_indicator N i j (mem_range.mp hi) (mem_range.mp hj)]
  calc
    (∑ i ∈ range N, ∑ j ∈ range N,
        cosKernel N p i * cosKernel N p j * gaussianCovariance b N i j)
        = ∑ i ∈ range N, ∑ j ∈ range N,
            cosKernel N p i * cosKernel N p j *
              (b ^ 2 * ∑ m ∈ range N,
                (if m ≤ i then (1 : ℝ) else 0) * (if m ≤ j then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hstep i hi j hj]
    _ = ∑ i ∈ range N, ∑ j ∈ range N, ∑ m ∈ range N,
          b ^ 2 * ((cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) *
            (cosKernel N p j * (if m ≤ j then (1 : ℝ) else 0))) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          ring
    _ = b ^ 2 * ∑ i ∈ range N, ∑ j ∈ range N, ∑ m ∈ range N,
          (cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) *
            (cosKernel N p j * (if m ≤ j then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
    _ = b ^ 2 * ∑ m ∈ range N,
          (∑ i ∈ range N, cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) *
            (∑ j ∈ range N, cosKernel N p j * (if m ≤ j then (1 : ℝ) else 0)) := by
          rw [triple_sum_factor]
    _ = b ^ 2 * ∑ m ∈ range N,
          (∑ i ∈ range N, cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) ^ 2 := by
          congr 1
          apply Finset.sum_congr rfl
          intro m hm
          ring

/-! ### Finite cosine sums at the Rouse angle / Rouse 角处的有限余弦和 -/

lemma theta_ne_two_pi_mul (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∀ k : ℤ, ((p : ℝ) * Real.pi / (N : ℝ)) ≠ k * (2 * Real.pi) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hplt : (p : ℝ) < (N : ℝ) := by exact_mod_cast hpN
  have htheta_pos : 0 < (p : ℝ) * Real.pi / (N : ℝ) := by positivity
  have htheta_lt : (p : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  intro k hk
  rcases lt_trichotomy k 0 with h | h | h
  · have hle : (k : ℝ) ≤ -1 := by
      exact_mod_cast (by omega : k ≤ -1)
    have : (k : ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
    linarith
  · subst h
    simp only [Int.cast_zero, zero_mul] at hk
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hNne, hpi] at hk
    nlinarith [hppos, Real.pi_pos]
  · have hge : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k)
    have : (k : ℝ) * (2 * Real.pi) ≥ 2 * Real.pi := by nlinarith [Real.pi_pos]
    linarith

lemma sin_half_theta_pos (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    Real.sin (((p : ℝ) * Real.pi / (N : ℝ)) / 2) ≠ 0 := by
  apply sin_ne_zero_of_bounds
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    positivity
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have : 0 < (p : ℝ) * Real.pi / (N : ℝ) := by positivity
    nlinarith [Real.pi_pos]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hplt : (p : ℝ) < (N : ℝ) := by exact_mod_cast hpN
    have htheta_lt : (p : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]

lemma sin_theta_pos (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ≠ 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  apply sin_ne_zero_of_bounds
  · positivity
  · have : 0 < (p : ℝ) * Real.pi / (2 * (N : ℝ)) := by positivity
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    have hplt : (p : ℝ) < (N : ℝ) := by exact_mod_cast hpN
    nlinarith [Real.pi_pos]

lemma sum_cosKernel_zero (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∑ i ∈ range N, cosKernel N p i = 0 := by
  have h := Real.sum_cos N (theta_ne_two_pi_mul N p hN hp0 hpN)
    (((p : ℝ) * Real.pi / (N : ℝ)) / 2)
  have h1 : ∀ i : ℕ, Real.cos ((p : ℝ) * Real.pi / (N : ℝ) * (i : ℝ) +
      ((p : ℝ) * Real.pi / (N : ℝ)) / 2) = cosKernel N p i := by
    intro i
    rw [cosKernel_eq]
    congr 1
    ring
  simp_rw [h1] at h
  rw [h]
  have harg : (((N : ℝ) - 1) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2 +
      ((p : ℝ) * Real.pi / (N : ℝ)) / 2) =
      (N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2 := by ring
  rw [harg]
  have hNθ : (N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) = (p : ℝ) * Real.pi := by
    field_simp
  have hsin : Real.sin ((N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) *
      Real.cos ((N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) = 0 := by
    have h2 : Real.sin ((N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) =
        2 * Real.sin ((N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) *
          Real.cos ((N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) := by
      conv_lhs => rw [show (N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) =
        2 * ((N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) by ring]
      rw [Real.sin_two_mul]
    have harg2 : (N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2 = (p : ℝ) * Real.pi / 2 := by
      rw [hNθ]
    rw [harg2]
    rw [hNθ, Real.sin_nat_mul_pi] at h2
    linarith
  rw [hsin, zero_div]

lemma sum_cosKernel_prefix (N p m : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∑ i ∈ range m, cosKernel N p i =
      Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) /
        (2 * Real.sin (((p : ℝ) * Real.pi / (N : ℝ)) / 2)) := by
  have h := Real.sum_cos m (theta_ne_two_pi_mul N p hN hp0 hpN)
    (((p : ℝ) * Real.pi / (N : ℝ)) / 2)
  have h1 : ∀ i : ℕ, Real.cos ((p : ℝ) * Real.pi / (N : ℝ) * (i : ℝ) +
      ((p : ℝ) * Real.pi / (N : ℝ)) / 2) = cosKernel N p i := by
    intro i
    rw [cosKernel_eq]
    congr 1
    ring
  simp_rw [h1] at h
  rw [h]
  have harg : (((m : ℝ) - 1) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2 +
      ((p : ℝ) * Real.pi / (N : ℝ)) / 2) =
      (m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2 := by ring
  rw [harg]
  have hsin : Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) =
      2 * Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) *
        Real.cos ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) := by
    conv_lhs => rw [show (m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) =
      2 * ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) / 2) by ring]
    rw [Real.sin_two_mul]
  rw [hsin]
  ring

lemma tail_sum_eq (N p m : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) (hm : m ≤ N) :
    ∑ i ∈ range N, cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0) =
      -Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) /
        (2 * Real.sin (((p : ℝ) * Real.pi / (N : ℝ)) / 2)) := by
  have hNm : m + (N - m) = N := Nat.add_sub_of_le hm
  have htail : (∑ i ∈ range N, cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) =
      ∑ i ∈ range (N - m), cosKernel N p (m + i) := by
    have hsplit := Finset.sum_range_add
      (fun i => cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) m (N - m)
    rw [hNm] at hsplit
    rw [hsplit]
    have hfirst : (∑ x ∈ range m, cosKernel N p x * (if m ≤ x then (1 : ℝ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxm : x < m := mem_range.mp hx
      have hnot : ¬ m ≤ x := by omega
      simp [hnot]
    rw [hfirst, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    have hle : m ≤ m + x := Nat.le_add_right m x
    simp [hle]
  have hcsplit : (∑ i ∈ range N, cosKernel N p i) =
      ∑ i ∈ range m, cosKernel N p i +
        ∑ i ∈ range (N - m), cosKernel N p (m + i) := by
    have hsplit := Finset.sum_range_add (fun i => cosKernel N p i) m (N - m)
    rw [hNm] at hsplit
    exact hsplit
  have hprefix := sum_cosKernel_prefix N p m hN hp0 hpN
  have htotal := sum_cosKernel_zero N p hN hp0 hpN
  have htail_value : (∑ i ∈ range (N - m), cosKernel N p (m + i)) =
      -(Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) /
        (2 * Real.sin (((p : ℝ) * Real.pi / (N : ℝ)) / 2))) := by
    have h1 : (∑ i ∈ range (N - m), cosKernel N p (m + i)) =
        (∑ i ∈ range N, cosKernel N p i) - ∑ i ∈ range m, cosKernel N p i := by
      linarith
    rw [h1, htotal, hprefix]
    ring
  rw [htail, htail_value]
  ring

lemma theta_ne_int_pi (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∀ k : ℤ, ((p : ℝ) * Real.pi / (N : ℝ)) ≠ k * Real.pi := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hplt : (p : ℝ) < (N : ℝ) := by exact_mod_cast hpN
  have htheta_pos : 0 < (p : ℝ) * Real.pi / (N : ℝ) := by positivity
  have htheta_lt : (p : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  intro k hk
  rcases lt_trichotomy k 0 with h | h | h
  · have hle : (k : ℝ) ≤ -1 := by
      exact_mod_cast (by omega : k ≤ -1)
    have : (k : ℝ) * Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
    linarith
  · subst h
    simp only [Int.cast_zero, zero_mul] at hk
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hNne, hpi] at hk
    nlinarith [hppos, Real.pi_pos]
  · have hge : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k)
    have : (k : ℝ) * Real.pi ≥ Real.pi := by nlinarith [Real.pi_pos]
    linarith

lemma sum_cos_two_theta (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∑ m ∈ range N, Real.cos (2 * ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)))) = 0 := by
  have hcos : ∀ k : ℤ, (2 * ((p : ℝ) * Real.pi / (N : ℝ))) ≠ k * (2 * Real.pi) := by
    intro k hk
    apply theta_ne_int_pi N p hN hp0 hpN k
    linarith
  have h := Real.sum_cos N hcos (0 : ℝ)
  have h1 : ∀ i : ℕ, Real.cos (2 * ((p : ℝ) * Real.pi / (N : ℝ)) * (i : ℝ) + 0) =
      Real.cos (2 * ((i : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)))) := by
    intro i
    congr 1
    ring
  simp_rw [h1] at h
  rw [h]
  have harg : (((N : ℝ) - 1) * (2 * ((p : ℝ) * Real.pi / (N : ℝ))) / 2 + 0) =
      ((N : ℝ) - 1) * ((p : ℝ) * Real.pi / (N : ℝ)) := by ring
  rw [harg]
  have hNθ : (N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) = (p : ℝ) * Real.pi := by
    field_simp
  have hsinN : Real.sin ((N : ℝ) * (2 * ((p : ℝ) * Real.pi / (N : ℝ))) / 2) = 0 := by
    have harg2 : (N : ℝ) * (2 * ((p : ℝ) * Real.pi / (N : ℝ))) / 2 =
        (p : ℝ) * Real.pi := by
      calc (N : ℝ) * (2 * ((p : ℝ) * Real.pi / (N : ℝ))) / 2 =
          (N : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)) := by ring
        _ = (p : ℝ) * Real.pi := hNθ
    rw [harg2, Real.sin_nat_mul_pi]
  rw [hsinN]
  simp

lemma sum_sin_sq (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∑ m ∈ range N, Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) ^ 2 =
      (N : ℝ) / 2 := by
  have hterm : ∀ m : ℕ, Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) ^ 2 =
      (1 - Real.cos (2 * ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))))) / 2 := by
    intro m
    have h := Real.cos_two_mul' ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)))
    have h2 := Real.cos_sq_add_sin_sq ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ)))
    linarith
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rw [sum_cos_two_theta N p hN hp0 hpN]
  simp

/-! ### The amplitude theorem / 振幅定理 -/

theorem modeVariance_gaussian (N : ℕ) (b : ℝ) (p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    modeVariance N (gaussianCovariance b N) p =
      b ^ 2 / (4 * Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2) := by
  have hs : Real.sin (((p : ℝ) * Real.pi / (N : ℝ)) / 2) ≠ 0 :=
    sin_half_theta_pos N p hN hp0 hpN
  unfold modeVariance
  rw [covariance_quadform N b p hN]
  have htail_sq : ∀ m ∈ range N,
      (∑ i ∈ range N, cosKernel N p i * (if m ≤ i then (1 : ℝ) else 0)) ^ 2 =
        Real.sin ((m : ℝ) * ((p : ℝ) * Real.pi / (N : ℝ))) ^ 2 /
          (4 * Real.sin (((p : ℝ) * Real.pi / (N : ℝ)) / 2) ^ 2) := by
    intro m hm
    rw [tail_sum_eq N p m hN hp0 hpN (le_of_lt (mem_range.mp hm))]
    field_simp
    ring
  rw [Finset.sum_congr rfl htail_sq]
  rw [← Finset.sum_div]
  rw [sum_sin_sq N p hN hp0 hpN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have harg : ((p : ℝ) * Real.pi / (N : ℝ)) / 2 = (p : ℝ) * Real.pi / (2 * (N : ℝ)) := by
    ring
  rw [harg]
  field_simp

end
end Rouse
