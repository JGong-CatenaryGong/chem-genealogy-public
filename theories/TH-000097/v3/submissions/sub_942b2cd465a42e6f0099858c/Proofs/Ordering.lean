import Proofs.Moments

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Proofs.Ordering — Cauchy–Schwarz, the variance identity and the equality case
  / Cauchy–Schwarz、方差恒等式与等号情形。

  【中文】本模块证明卡片中次序关系部分：
  * `MultiexponentialDecay.firstMoment_pos` / `secondMoment_pos` — 两个矩严格为正；
  * `MultiexponentialDecay.weighted_cauchy_schwarz` — 加权 Cauchy–Schwarz 不等式
    $(\sum_ia_i\tau_i)^2\le(\sum_ia_i)(\sum_ia_i\tau_i^2)$；
  * `MultiexponentialDecay.tauA_le_tauI` — $\tau_I\ge\tau_A$；
  * `MultiexponentialDecay.weightVariance_eq` — 权重方差的闭式
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2=(A\sum_ia_i\tau_i^2-(\sum_ia_i\tau_i)^2)/A^2$；
  * `MultiexponentialDecay.tauI_sub_tauA_eq` — 两者之差等于该非负方差除以
    $\sum_ia_i\tau_i/A$；
  * `MultiexponentialDecay.tauI_eq_tauA_iff_of_pos` / `tauI_eq_tauA_iff_uniform` —
    等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。

  [English] This module proves the ordering part of the card:
  * `MultiexponentialDecay.firstMoment_pos` / `secondMoment_pos` — both moments are strictly
    positive;
  * `MultiexponentialDecay.weighted_cauchy_schwarz` — the weighted Cauchy–Schwarz inequality
    $(\sum_ia_i\tau_i)^2\le(\sum_ia_i)(\sum_ia_i\tau_i^2)$;
  * `MultiexponentialDecay.tauA_le_tauI` — $\tau_I\ge\tau_A$;
  * `MultiexponentialDecay.weightVariance_eq` — the closed form of the weighted variance
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2=(A\sum_ia_i\tau_i^2-(\sum_ia_i\tau_i)^2)/A^2$;
  * `MultiexponentialDecay.tauI_sub_tauA_eq` — the difference of the two averages is that
    nonnegative variance divided by $\sum_ia_i\tau_i/A$;
  * `MultiexponentialDecay.tauI_eq_tauA_iff_of_pos` / `tauI_eq_tauA_iff_uniform` — equality holds
    iff every component with $a_i>0$ has the same $\tau_i$.
-/

namespace FLTMOM

open Real MeasureTheory Set

namespace MultiexponentialDecay

variable {n : ℕ}

/-- At least one component has a strictly positive amplitude, because `A = ∑ i, a i > 0`.
    / 由于 $A=\sum_ia_i>0$，至少存在一个振幅严格为正的组分。 -/
theorem exists_pos_amplitude (M : MultiexponentialDecay n) : ∃ i, M.a i > 0 := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => M.ha j)).mp M.hA
  exact ⟨i, hi⟩

theorem totalAmplitude_pos (M : MultiexponentialDecay n) : 0 < M.totalAmplitude := M.hA

theorem totalAmplitude_ne_zero (M : MultiexponentialDecay n) : M.totalAmplitude ≠ 0 :=
  ne_of_gt M.totalAmplitude_pos

/-- `∑ i, a i * τ i > 0`. / $\sum_ia_i\tau_i>0$。 -/
theorem firstMoment_pos (M : MultiexponentialDecay n) : 0 < M.firstMoment := by
  obtain ⟨i, hi⟩ := M.exists_pos_amplitude
  unfold firstMoment
  exact Finset.sum_pos' (fun j _ => mul_nonneg (M.ha j) (M.hτ j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (M.hτ i)⟩

theorem firstMoment_ne_zero (M : MultiexponentialDecay n) : M.firstMoment ≠ 0 :=
  ne_of_gt M.firstMoment_pos

/-- `∑ i, a i * τ i ^ 2 > 0`. / $\sum_ia_i\tau_i^2>0$。 -/
theorem secondMoment_pos (M : MultiexponentialDecay n) : 0 < M.secondMoment := by
  obtain ⟨i, hi⟩ := M.exists_pos_amplitude
  unfold secondMoment
  exact Finset.sum_pos' (fun j _ => mul_nonneg (M.ha j) (sq_nonneg (M.τ j)))
    ⟨i, Finset.mem_univ i, mul_pos hi (sq_pos_of_pos (M.hτ i))⟩

/-- The weighted Cauchy–Schwarz inequality of the card:
    `(∑ i, a i * τ i) ^ 2 ≤ (∑ i, a i) * (∑ i, a i * τ i ^ 2)`.
    / 卡片所用的加权 Cauchy–Schwarz 不等式：
    $(\sum_ia_i\tau_i)^2\le(\sum_ia_i)(\sum_ia_i\tau_i^2)$。 -/
theorem weighted_cauchy_schwarz (M : MultiexponentialDecay n) :
    M.firstMoment ^ 2 ≤ M.totalAmplitude * M.secondMoment := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (M.a i)) (fun i => Real.sqrt (M.a i) * M.τ i)
  have h1 : (∑ i : Fin n, Real.sqrt (M.a i) * (Real.sqrt (M.a i) * M.τ i)) = M.firstMoment := by
    unfold firstMoment
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsqrt : Real.sqrt (M.a i) * Real.sqrt (M.a i) = M.a i := Real.mul_self_sqrt (M.ha i)
    calc Real.sqrt (M.a i) * (Real.sqrt (M.a i) * M.τ i)
        = (Real.sqrt (M.a i) * Real.sqrt (M.a i)) * M.τ i := by ring
      _ = M.a i * M.τ i := by rw [hsqrt]
  have h2 : (∑ i : Fin n, (Real.sqrt (M.a i)) ^ 2) = M.totalAmplitude := by
    unfold totalAmplitude
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (M.ha i)
  have h3 : (∑ i : Fin n, (Real.sqrt (M.a i) * M.τ i) ^ 2) = M.secondMoment := by
    unfold secondMoment
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (M.ha i)]
  rw [h1, h2, h3] at h
  exact h

/-- The ordering of the card: `τ_A ≤ τ_I`.
    / 卡片的次序关系：$\tau_A\le\tau_I$。 -/
theorem tauA_le_tauI (M : MultiexponentialDecay n) : M.tauA ≤ M.tauI := by
  rw [M.tauI_eq_closed_form]
  unfold tauA
  rw [div_le_div_iff₀ M.totalAmplitude_pos M.firstMoment_pos]
  have h := M.weighted_cauchy_schwarz
  calc M.firstMoment * M.firstMoment
      = M.firstMoment ^ 2 := (sq M.firstMoment).symm
    _ ≤ M.totalAmplitude * M.secondMoment := h
    _ = M.secondMoment * M.totalAmplitude := mul_comm _ _

/-- The weighted variance of the lifetimes is nonnegative.
    / 寿命的加权方差非负。 -/
theorem weightVariance_nonneg (M : MultiexponentialDecay n) : 0 ≤ M.weightVariance := by
  unfold weightVariance
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (div_nonneg (M.ha i) M.totalAmplitude_pos.le) (sq_nonneg _)

/-- Closed form of the weighted variance:
    `∑ i, (a i / A) * (τ i - τ_A) ^ 2 = (A * ∑ i, a i * τ i ^ 2 - (∑ i, a i * τ i) ^ 2) / A ^ 2`.
    / 加权方差的闭式：
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2=(A\sum_ia_i\tau_i^2-(\sum_ia_i\tau_i)^2)/A^2$。 -/
theorem weightVariance_eq (M : MultiexponentialDecay n) :
    M.weightVariance =
      (M.totalAmplitude * M.secondMoment - M.firstMoment ^ 2) / M.totalAmplitude ^ 2 := by
  have hA : M.totalAmplitude ≠ 0 := M.totalAmplitude_ne_zero
  have h1 : M.weightVariance = (∑ i, M.a i * (M.τ i - M.tauA) ^ 2) / M.totalAmplitude := by
    unfold weightVariance
    have hterm : ∀ i, (M.a i / M.totalAmplitude) * (M.τ i - M.tauA) ^ 2 =
        (M.a i * (M.τ i - M.tauA) ^ 2) / M.totalAmplitude := fun _ => by ring
    simp_rw [hterm]
    rw [← Finset.sum_div]
  rw [h1]
  have h2 : (∑ i, M.a i * (M.τ i - M.tauA) ^ 2) =
      M.secondMoment - 2 * M.tauA * M.firstMoment + M.tauA ^ 2 * M.totalAmplitude := by
    have hterm : ∀ i, M.a i * (M.τ i - M.tauA) ^ 2 =
        M.a i * (M.τ i) ^ 2 - 2 * M.tauA * (M.a i * M.τ i) + M.tauA ^ 2 * M.a i :=
      fun _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [h2]
  unfold tauA
  field_simp
  ring

/-- The difference of the two mean lifetimes is the nonnegative weighted variance divided by
    `∑ i, a i * τ i / A`, as stated in the card.
    / 两种平均寿命之差等于该非负加权方差除以 $\sum_ia_i\tau_i/A$（卡片原述）。 -/
theorem tauI_sub_tauA_eq (M : MultiexponentialDecay n) :
    M.tauI - M.tauA = M.weightVariance / (M.firstMoment / M.totalAmplitude) := by
  rw [M.tauI_eq_closed_form, M.weightVariance_eq]
  unfold tauA
  have hA : M.totalAmplitude ≠ 0 := M.totalAmplitude_ne_zero
  have hS : M.firstMoment ≠ 0 := M.firstMoment_ne_zero
  field_simp

/-- Equality holds iff every component with `a i > 0` has `τ i = τ_A`.
    / 等号成立当且仅当每个 $a_i>0$ 的组分满足 $\tau_i=\tau_A$。 -/
theorem tauI_eq_tauA_iff_of_pos (M : MultiexponentialDecay n) :
    M.tauI = M.tauA ↔ ∀ i, M.a i > 0 → M.τ i = M.tauA := by
  have hdiff := M.tauI_sub_tauA_eq
  have hden : 0 < M.firstMoment / M.totalAmplitude := div_pos M.firstMoment_pos M.totalAmplitude_pos
  constructor
  · intro h i hi
    have hv : M.weightVariance = 0 := by
      have h0 : M.tauI - M.tauA = 0 := sub_eq_zero.mpr h
      rw [hdiff] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden)
    unfold weightVariance at hv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (div_nonneg (M.ha j) M.totalAmplitude_pos.le) (sq_nonneg _))).mp hv
    have hi0 := hall i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with h1 | h2
    · rcases div_eq_zero_iff.mp h1 with h1 | h1
      · exact absurd h1 (ne_of_gt hi)
      · exact absurd h1 M.totalAmplitude_ne_zero
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · intro h
    have hv : M.weightVariance = 0 := by
      unfold weightVariance
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hai : M.a i > 0
      · rw [h i hai, sub_self]
        ring
      · have h0 : M.a i = 0 := le_antisymm (not_lt.mp hai) (M.ha i)
        rw [h0]
        ring
    have h0 : M.tauI - M.tauA = 0 := by rw [hdiff, hv, zero_div]
    exact sub_eq_zero.mp h0

/-- Under `UniformLifetime`, the amplitude-weighted mean lifetime equals the common lifetime of
    every contributing component. / 在 `UniformLifetime` 下，振幅加权平均寿命等于各贡献组分的共同寿命。 -/
theorem tauA_eq_of_uniform (M : MultiexponentialDecay n) (h : M.UniformLifetime) {i : Fin n}
    (hi : M.a i > 0) : M.tauA = M.τ i := by
  have hsum : M.firstMoment = M.τ i * M.totalAmplitude := by
    unfold firstMoment totalAmplitude
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : M.a j > 0
    · rw [h j i hj hi]
      ring
    · have h0 : M.a j = 0 := le_antisymm (not_lt.mp hj) (M.ha j)
      rw [h0]
      ring
  unfold tauA
  rw [hsum]
  have hA : M.totalAmplitude ≠ 0 := M.totalAmplitude_ne_zero
  field_simp

/-- The equality case of the card: `τ_I = τ_A` iff every component with `a i > 0` has the same
    lifetime `τ i`. / 卡片的等号情形：$\tau_I=\tau_A$ 当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。 -/
theorem tauI_eq_tauA_iff_uniform (M : MultiexponentialDecay n) :
    M.tauI = M.tauA ↔ M.UniformLifetime := by
  rw [M.tauI_eq_tauA_iff_of_pos]
  constructor
  · intro h i j hi hj
    rw [h i hi, h j hj]
  · intro h i hi
    rw [M.tauA_eq_of_uniform h hi]

end MultiexponentialDecay

end FLTMOM
