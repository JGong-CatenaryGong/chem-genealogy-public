/-
  Proofs for the relation between TH-000255 (AIEHET) and TH-000097 (FLTMOM).

  The right-hand multiexponential model `M` is decoded on its positive-amplitude
  support into the left-hand finite heterogeneous model `bridgeModel M` with
  weights `w_i = a_i / A` and rates `λ_i = 1 / τ_i`.  Under this decoder:

  * `intensity_eq_amplitude_mul_emission`: the right intensity equals `A` times
    the left normalized emission trace;
  * `meanRate_bridgeModel` / `secondMoment_bridgeModel`: the left initial
    log-slope and initial curvature equal the `a_i / A`-weighted moments of the
    reciprocal lifetimes `1 / τ_i`;
  * `integral_emission_eq_tauA` / `integral_mul_emission_eq_secondMoment_div`:
    the two right integral moments are the two integral moments of the left
    normalized emission trace;
  * `curvature_pos_iff_tau_strict` / `curvature_eq_zero_iff_tau_eq`: the left
    curvature-heterogeneity criterion is equivalent to the right strict/equality
    lifetime-ordering criterion;
  * `curvature_pos_iff_distinct_lifetimes`: the strict criteria agree with the
    existence of two positive-amplitude components with distinct lifetimes.

  本文件证明 TH-000255（AIEHET）与 TH-000097（FLTMOM）在显式解码映射下的
  关系：右侧强度等于总振幅乘以左侧归一化发射轨迹；左侧初始斜率与初始曲率
  分别等于以 `a_i/A` 为权重的 `1/τ_i` 一阶与二阶矩；右侧两个积分矩正是左侧
  归一化发射轨迹的两个积分矩；左侧曲率异质性判据与右侧寿命次序严格/等号
  判据等价；严格判据等价于存在两个正振幅组分具有不同寿命。
-/
import Definitions

set_option linter.unusedVariables false

noncomputable section

open Classical
open scoped BigOperators

namespace ChemRelation

open AIEHET FLTMOM

/-- Weighted support-sum lemma: for any function `g`, the `a_i`-weighted sum
    over the positive-amplitude support equals the corresponding sum over
    `Fin n`, because zero-amplitude terms vanish.
    / 加权支撑求和引理：对任意函数 `g`，正振幅支撑集上的 `a_i` 加权和等于
    `Fin n` 上的和，因为零振幅项为零。 -/
lemma sum_support_mul {n : ℕ} (M : FLTMOM.MultiexponentialDecay n)
    (g : Fin n → ℝ) :
    (∑ i : PosSupport M, M.a i.1 * g i.1) = ∑ i : Fin n, M.a i * g i := by
  have hfilter :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < M.a i), M.a i * g i) =
        ∑ i : Fin n, M.a i * g i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < M.a i
    · simp [hi]
    · have h0 : M.a i = 0 := by linarith [M.ha i]
      simp [h0]
  calc
    (∑ i : PosSupport M, M.a i.1 * g i.1)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < M.a i), M.a i * g i := by
          symm
          exact Finset.sum_subtype _ (by intro x; simp) (fun i => M.a i * g i)
    _ = ∑ i : Fin n, M.a i * g i := hfilter

/-- Normalized trace identity: the right-hand intensity is `A` times the left
    normalized emission of the decoded model.
    / 归一化轨迹恒等式：右侧强度等于总振幅 `A` 乘以解码后左侧模型的归一化发射轨迹。 -/
lemma intensity_eq_amplitude_mul_emission {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) (t : ℝ) :
    M.intensity t = M.totalAmplitude * AIEHET.emission (bridgeModel M) t := by
  unfold FLTMOM.MultiexponentialDecay.intensity AIEHET.emission
  change (∑ i : Fin n, M.a i * Real.exp (-(t / M.τ i))) =
    M.totalAmplitude * ∑ i : PosSupport M,
      (M.a i.1 / M.totalAmplitude) * Real.exp (-((1 / M.τ i.1) * t))
  rw [Finset.mul_sum]
  have hA : M.totalAmplitude ≠ 0 :=
    ne_of_gt (FLTMOM.MultiexponentialDecay.totalAmplitude_pos M)
  have hterm : ∀ i : PosSupport M,
      M.totalAmplitude *
          ((M.a i.1 / M.totalAmplitude) * Real.exp (-((1 / M.τ i.1) * t))) =
        M.a i.1 * Real.exp (-((1 / M.τ i.1) * t)) := by
    intro i
    field_simp
  simp_rw [hterm]
  rw [sum_support_mul M (fun i => Real.exp (-((1 / M.τ i) * t)))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring_nf

/-- Normalized emission is the right intensity divided by the total amplitude.
    / 归一化发射等于右侧强度除以总振幅。 -/
lemma emission_eq_intensity_div {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.emission (bridgeModel M) =
      fun t : ℝ => M.intensity t / M.totalAmplitude := by
  funext t
  rw [intensity_eq_amplitude_mul_emission]
  have hA : M.totalAmplitude ≠ 0 :=
    ne_of_gt (FLTMOM.MultiexponentialDecay.totalAmplitude_pos M)
  field_simp

/-- Left initial slope and mean rate decode to the `a_i / A`-weighted mean of
    the reciprocal lifetimes `1 / τ_i`.
    / 左侧初始斜率与平均速率解码为以 `a_i / A` 为权重的 `1 / τ_i` 平均值。 -/
lemma meanRate_bridgeModel {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.meanRate (bridgeModel M) =
      (∑ i : Fin n, M.a i * (1 / M.τ i)) / M.totalAmplitude := by
  unfold AIEHET.meanRate
  have hterm : ∀ i : PosSupport M,
      (bridgeModel M).w i * (bridgeModel M).rate i =
        (M.a i.1 * (1 / M.τ i.1)) / M.totalAmplitude := by
    intro i
    unfold bridgeModel
    ring_nf
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  exact sum_support_mul M (fun i => 1 / M.τ i)

/-- Left initial second derivative and second moment decode to the
    `a_i / A`-weighted second moment of the reciprocal lifetimes.
    / 左侧初始二阶导数与二阶矩解码为以 `a_i / A` 为权重的 `1 / τ_i` 二阶矩。 -/
lemma secondMoment_bridgeModel {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.secondMoment (bridgeModel M) =
      (∑ i : Fin n, M.a i * (1 / M.τ i) ^ 2) / M.totalAmplitude := by
  unfold AIEHET.secondMoment
  have hterm : ∀ i : PosSupport M,
      (bridgeModel M).w i * ((bridgeModel M).rate i) ^ 2 =
        (M.a i.1 * (1 / M.τ i.1) ^ 2) / M.totalAmplitude := by
    intro i
    unfold bridgeModel
    ring_nf
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  exact sum_support_mul M (fun i => (1 / M.τ i) ^ 2)

/-- Left initial slope identity transfers to the decoded model:
    `-I'(0) = meanRate`.  / 左侧初始斜率恒等式迁移到解码模型：`-I'(0) = meanRate`。 -/
lemma initial_log_slope_bridgeModel {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    -AIEHET.initialSlope (bridgeModel M) = AIEHET.meanRate (bridgeModel M) :=
  AIEHET.neg_initialSlope_eq_meanRate (bridgeModel M)

/-- Left initial curvature identity transfers to the decoded model:
    `I''(0) = secondMoment`.  / 左侧初始曲率恒等式迁移到解码模型：`I''(0) = secondMoment`。 -/
lemma initial_curvature_bridgeModel {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.initialCurvature (bridgeModel M) = AIEHET.secondMoment (bridgeModel M) :=
  AIEHET.initialCurvature_eq (bridgeModel M)

/-- The first integral moment of the decoded left emission equals the right
    amplitude-weighted mean lifetime `τ_A = (∑ a_i τ_i) / A`.
    / 解码后左侧发射轨迹的零阶积分矩等于右侧振幅加权平均寿命 `τ_A`。 -/
lemma integral_emission_eq_tauA {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), AIEHET.emission (bridgeModel M) t) = M.tauA := by
  have hEq : AIEHET.emission (bridgeModel M) =
      fun t : ℝ => M.intensity t / M.totalAmplitude :=
    emission_eq_intensity_div M
  rw [hEq, MeasureTheory.integral_div,
    FLTMOM.MultiexponentialDecay.integral_intensity]
  unfold FLTMOM.MultiexponentialDecay.tauA FLTMOM.MultiexponentialDecay.firstMoment
    FLTMOM.MultiexponentialDecay.totalAmplitude
  rfl

/-- The second integral moment of the decoded left emission equals
    `(∑ a_i τ_i²) / A`.
    / 解码后左侧发射轨迹的一阶积分矩等于 `(∑ a_i τ_i²) / A`。 -/
lemma integral_mul_emission_eq_secondMoment_div {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), t * AIEHET.emission (bridgeModel M) t) =
      M.secondMoment / M.totalAmplitude := by
  have hfun : (fun t : ℝ => t * AIEHET.emission (bridgeModel M) t) =
      fun t : ℝ => (t * M.intensity t) / M.totalAmplitude := by
    funext t
    rw [emission_eq_intensity_div M]
    ring_nf
  rw [hfun, MeasureTheory.integral_div,
    FLTMOM.MultiexponentialDecay.integral_mul_intensity]
  unfold FLTMOM.MultiexponentialDecay.secondMoment
    FLTMOM.MultiexponentialDecay.totalAmplitude
  rfl

/-- The right integrated-intensity-weighted mean lifetime `τ_I` is the ratio of
    the two integral moments of the decoded left normalized emission trace.
    / 右侧积分强度加权平均寿命 `τ_I` 是解码后左侧归一化发射轨迹两个积分矩之比。 -/
lemma tauI_eq_emission_ratio {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    M.tauI =
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t * AIEHET.emission (bridgeModel M) t) /
        (∫ t : ℝ in Set.Ioi (0 : ℝ), AIEHET.emission (bridgeModel M) t) := by
  rw [integral_mul_emission_eq_secondMoment_div, integral_emission_eq_tauA]
  rw [FLTMOM.MultiexponentialDecay.tauI_eq_closed_form]
  unfold FLTMOM.MultiexponentialDecay.tauA FLTMOM.MultiexponentialDecay.firstMoment
    FLTMOM.MultiexponentialDecay.secondMoment
  have hA : M.totalAmplitude ≠ 0 :=
    ne_of_gt (FLTMOM.MultiexponentialDecay.totalAmplitude_pos M)
  have hS : M.firstMoment ≠ 0 := FLTMOM.MultiexponentialDecay.firstMoment_ne_zero M
  field_simp

/-- Distinctness of reciprocal lifetimes on the support equals distinctness of
    the underlying lifetimes.  / 支撑集上倒数寿命互异等价于原寿命互异。 -/
lemma rate_ne_iff_tau_ne {n : ℕ} (M : FLTMOM.MultiexponentialDecay n)
    (i j : PosSupport M) :
    (bridgeModel M).rate i ≠ (bridgeModel M).rate j ↔ M.τ i.1 ≠ M.τ j.1 := by
  have hτi : M.τ i.1 ≠ 0 := ne_of_gt (M.hτ i.1)
  have hτj : M.τ j.1 ≠ 0 := ne_of_gt (M.hτ j.1)
  unfold bridgeModel
  simp only
  have hdiv : (1 / M.τ i.1 = 1 / M.τ j.1) ↔ (M.τ i.1 = M.τ j.1) := by
    rw [div_eq_div_iff hτi hτj]
    simp [eq_comm]
  exact not_congr hdiv

/-- The left strict curvature criterion translates to the existence of two
    positive-amplitude components with distinct right lifetimes.
    / 左侧严格曲率判据翻译为存在两个正振幅组分具有不同的右侧寿命。 -/
lemma curvature_pos_iff_distinct_lifetimes {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    0 < AIEHET.curvatureInvariant (bridgeModel M) ↔
      ∃ i j : Fin n, 0 < M.a i ∧ 0 < M.a j ∧ M.τ i ≠ M.τ j := by
  rw [AIEHET.curvatureInvariant_pos_iff_distinct_rates]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨i.1, j.1, i.2, j.2, (rate_ne_iff_tau_ne M i j).mp hij⟩
  · rintro ⟨i, j, hi, hj, hij⟩
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_⟩
    exact (rate_ne_iff_tau_ne M ⟨i, hi⟩ ⟨j, hj⟩).mpr hij

/-- The existence of two positive-amplitude components with distinct lifetimes
    is the negation of `UniformLifetime` (and hence of `τ_I = τ_A`).
    / 存在两个正振幅组分寿命不同等价于 `UniformLifetime` 的否定（亦即 `τ_I = τ_A` 的否定）。 -/
lemma distinct_lifetimes_iff_not_uniform {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    (∃ i j : Fin n, 0 < M.a i ∧ 0 < M.a j ∧ M.τ i ≠ M.τ j) ↔
      ¬ M.UniformLifetime := by
  unfold FLTMOM.MultiexponentialDecay.UniformLifetime
  constructor
  · rintro ⟨i, j, hi, hj, hne⟩ hall
    exact hne (hall i j hi hj)
  · intro h
    push Not at h
    obtain ⟨i, j, hi, hj, hne⟩ := h
    exact ⟨i, j, hi, hj, hne⟩

/-- **Core relation theorem (strict criteria).**  The left curvature
    heterogeneity criterion on the decoded model is equivalent to the strict
    lifetime ordering `τ_A < τ_I` of the right model.
    / **核心关系定理（严格判据）**：解码模型上的左侧曲率异质性判据等价于右侧
    模型的严格寿命次序 `τ_A < τ_I`。 -/
theorem curvature_pos_iff_tau_strict {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    0 < AIEHET.curvatureInvariant (bridgeModel M) ↔ M.tauA < M.tauI := by
  have hle : M.tauA ≤ M.tauI := FLTMOM.MultiexponentialDecay.tauA_le_tauI M
  have heq : M.tauI = M.tauA ↔ M.UniformLifetime :=
    FLTMOM.MultiexponentialDecay.tauI_eq_tauA_iff_uniform M
  have hleft : 0 < AIEHET.curvatureInvariant (bridgeModel M) ↔
      ¬ M.UniformLifetime := by
    rw [curvature_pos_iff_distinct_lifetimes,
      distinct_lifetimes_iff_not_uniform]
  constructor
  · intro hpos
    have hnotU : ¬ M.UniformLifetime := hleft.mp hpos
    have hne : M.tauI ≠ M.tauA := fun h => hnotU (heq.mp h)
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro hlt
    have hnotU : ¬ M.UniformLifetime := by
      intro hU
      have hEq : M.tauI = M.tauA := heq.mpr hU
      exact (ne_of_lt hlt) hEq.symm
    exact hleft.mpr hnotU

/-- **Core relation theorem (equality criteria).**  The left curvature
    invariant vanishes iff the right mean lifetimes coincide (`τ_I = τ_A`).
    / **核心关系定理（等号判据）**：左侧曲率不变量为零当且仅当右侧平均寿命相等
    （`τ_I = τ_A`）。 -/
theorem curvature_eq_zero_iff_tau_eq {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.curvatureInvariant (bridgeModel M) = 0 ↔ M.tauI = M.tauA := by
  rw [AIEHET.curvatureInvariant_eq_zero_iff_all_equal]
  have hall : (∀ i j : PosSupport M,
        (bridgeModel M).rate i = (bridgeModel M).rate j) ↔ M.UniformLifetime := by
    constructor
    · intro h i j hi hj
      have hr := h ⟨i, hi⟩ ⟨j, hj⟩
      have hτiff := rate_ne_iff_tau_ne M ⟨i, hi⟩ ⟨j, hj⟩
      by_contra hne
      exact (hτiff.mpr hne) hr
    · intro hU i j
      unfold bridgeModel
      simp only
      rw [hU i.1 j.1 i.2 j.2]
  rw [hall, FLTMOM.MultiexponentialDecay.tauI_eq_tauA_iff_uniform]

/-- The strict curvature criterion is equivalent to the negation of the right
    uniform-lifetime condition (a restatement of the right equality case).
    / 严格曲率判据等价于右侧一致寿命条件的否定（右侧等号情形的重述）。 -/
theorem curvature_pos_iff_not_uniform {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    0 < AIEHET.curvatureInvariant (bridgeModel M) ↔ ¬ M.UniformLifetime := by
  rw [curvature_pos_iff_distinct_lifetimes, distinct_lifetimes_iff_not_uniform]

/-- Nonnegativity of the left curvature invariant on the decoded model: the
    right lifetime-distribution variance is nonnegative.
    / 解码模型上左侧曲率不变量的非负性：右侧寿命分布的方差非负。 -/
lemma curvature_nonnegative_bridgeModel {n : ℕ}
    (M : FLTMOM.MultiexponentialDecay n) :
    0 ≤ AIEHET.curvatureInvariant (bridgeModel M) :=
  AIEHET.curvatureInvariant_nonneg (bridgeModel M)

/-- Bundled relation theorem for a right-hand multiexponential decay model.
    / 对右侧多指数衰减模型的打包关系定理。 -/
theorem result_package {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    (∀ t : ℝ, M.intensity t =
        M.totalAmplitude * AIEHET.emission (bridgeModel M) t) ∧
    (AIEHET.emission (bridgeModel M) 0 = 1) ∧
    (AIEHET.meanRate (bridgeModel M) =
        (∑ i : Fin n, M.a i * (1 / M.τ i)) / M.totalAmplitude) ∧
    (AIEHET.secondMoment (bridgeModel M) =
        (∑ i : Fin n, M.a i * (1 / M.τ i) ^ 2) / M.totalAmplitude) ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ), AIEHET.emission (bridgeModel M) t = M.tauA) ∧
    (∫ t : ℝ in Set.Ioi (0 : ℝ), t * AIEHET.emission (bridgeModel M) t =
        M.secondMoment / M.totalAmplitude) ∧
    (0 ≤ AIEHET.curvatureInvariant (bridgeModel M)) ∧
    (0 < AIEHET.curvatureInvariant (bridgeModel M) ↔ M.tauA < M.tauI) ∧
    (AIEHET.curvatureInvariant (bridgeModel M) = 0 ↔ M.tauI = M.tauA) :=
  ⟨fun t => intensity_eq_amplitude_mul_emission M t,
   AIEHET.emission_zero (bridgeModel M),
   meanRate_bridgeModel M,
   secondMoment_bridgeModel M,
   integral_emission_eq_tauA M,
   integral_mul_emission_eq_secondMoment_div M,
   curvature_nonnegative_bridgeModel M,
   curvature_pos_iff_tau_strict M,
   curvature_eq_zero_iff_tau_eq M⟩

end ChemRelation
