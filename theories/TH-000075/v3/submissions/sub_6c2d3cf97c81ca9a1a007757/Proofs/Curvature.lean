/-
  TH-000075 — classification of stationary points by Hessian eigenvalues.

  This file contains the classification theorems: a positive definite Hessian
  gives a local minimum, an index-one Hessian gives a first-order saddle point
  (a descent direction along the unique unstable mode and transverse
  stability), negative modes exclude a local minimum, and the two card classes
  are mutually exclusive.  Flat or multiply negative spectra fall outside the
  classification.

  TH-000075 —— 由 Hessian 本征值对驻点的分类。

  本文件包含分类定理：正定 Hessian 给出局部极小点；指数为 1 的 Hessian 给出一阶
  鞍点（沿唯一不稳定模的下降方向与横截稳定性）；负模排除局部极小点；卡片的两类
  互斥。零模或多个负模的谱落在该分类之外。
-/
import Proofs.Basic

namespace PESStat

open Finset

namespace StationaryModel

variable {n : ℕ}

/-- A strictly positive curvature list makes the model positive definite.

严格正的本征值列表使模型正定。 -/
theorem isPositiveDefinite_iff (M : StationaryModel n) :
    M.IsPositiveDefinite ↔ ∀ i, 0 < M.curvature i := Iff.rfl

/-- A positive definite Hessian yields a local minimum: every nonzero
displacement raises the energy, so `ε = 1` already witnesses the neighbourhood.

正定 Hessian 给出局部极小点：每个非零位移都使能量升高，`ε = 1` 即可作为邻域见证。 -/
theorem isLocalMinimum_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) : M.IsLocalMinimum := by
  refine ⟨1, one_pos, ?_⟩
  intro v hv _
  have hc := directionalCurvature_pos_of_positiveDefinite M h hv
  rw [potential_add]
  have hprod : 0 < (1 / 2 : ℝ) * M.directionalCurvature v := mul_pos (by norm_num) hc
  linarith

/-- A negative curvature list yields a local maximum: every nonzero
displacement lowers the energy.

负的本征值列表给出局部极大点：每个非零位移都使能量降低。 -/
theorem directionalCurvature_neg_of_negativeDefinite (M : StationaryModel n)
    (h : ∀ i, M.curvature i < 0) {v : Fin n → ℝ} (hv : v ≠ 0) :
    M.directionalCurvature v < 0 := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext fun i => hcon i)
  obtain ⟨i, hi⟩ := hex
  have hsingle : 0 < (-(M.curvature i)) * v i ^ 2 :=
    mul_pos (by linarith [h i]) (sq_pos_of_ne_zero hi)
  have hnonneg : ∀ j, 0 ≤ (-(M.curvature j)) * v j ^ 2 :=
    fun j => mul_nonneg (by linarith [h j]) (sq_nonneg _)
  have hle : (-(M.curvature i)) * v i ^ 2 ≤ ∑ j, (-(M.curvature j)) * v j ^ 2 :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hsum : (∑ j, (-(M.curvature j)) * v j ^ 2) = -M.directionalCurvature v := by
    unfold directionalCurvature
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  linarith

/-- A Hessian with all eigenvalues negative gives a local maximum.

全部本征值为负的 Hessian 给出局部极大点。 -/
theorem isLocalMaximum_of_negativeDefinite (M : StationaryModel n)
    (h : ∀ i, M.curvature i < 0) : M.IsLocalMaximum := by
  refine ⟨1, one_pos, ?_⟩
  intro v hv _
  have hc := directionalCurvature_neg_of_negativeDefinite M h hv
  rw [potential_add]
  have hprod : (1 / 2 : ℝ) * M.directionalCurvature v < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hc
  linarith

/-- A stationary point with a negative Hessian eigenvalue is not a local
minimum: an arbitrarily small step along the unstable mode lowers the energy.

存在负 Hessian 本征值的驻点不是局部极小点：沿不稳定模的任意小步长都使能量下降。 -/
theorem not_isLocalMinimum_of_negativeMode (M : StationaryModel n)
    (h : ∃ i, M.curvature i < 0) : ¬ M.IsLocalMinimum := by
  rintro ⟨ε, hε, hmin⟩
  obtain ⟨i, hi⟩ := h
  have hhalf : 0 < ε / 2 := by linarith
  have habs : |ε / 2| < ε := by
    rw [abs_of_pos hhalf]
    linarith
  have ht : ε / 2 ≠ 0 := ne_of_gt hhalf
  have hbox : InBox ε (modeDisplacement i (ε / 2)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [modeDisplacement] using habs
    · simpa [modeDisplacement, hj] using hε
  have hvne : modeDisplacement i (ε / 2) ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero i
    simp [modeDisplacement] at hcoord
    linarith
  have hlt := hmin _ hvne hbox
  rw [potential_add, directionalCurvature_modeDisplacement] at hlt
  have hneg : (1 / 2 : ℝ) * (M.curvature i * (ε / 2) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hi (sq_pos_of_ne_zero ht))
  linarith

/-- A positive number of negative modes produces an explicit negative
eigenvalue.

负模个数为正时可取到一个显式的负本征值。 -/
theorem exists_negativeMode_of_count_pos (M : StationaryModel n)
    (h : 0 < M.negativeModeCount) : ∃ i, M.curvature i < 0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- A positive number of negative modes excludes a local minimum.

负模个数为正排除局部极小点。 -/
theorem not_isLocalMinimum_of_negativeModeCount_pos (M : StationaryModel n)
    (h : 0 < M.negativeModeCount) : ¬ M.IsLocalMinimum :=
  not_isLocalMinimum_of_negativeMode M (exists_negativeMode_of_count_pos M h)

/-- A first-order saddle point is not a local minimum: the unique unstable mode
provides arbitrarily small descending directions.

一阶鞍点不是局部极小点：唯一的不稳定模提供任意小的下降方向。 -/
theorem not_isLocalMinimum_of_firstOrderSaddle (M : StationaryModel n)
    (h : M.IsFirstOrderSaddle) : ¬ M.IsLocalMinimum := by
  obtain ⟨i, hdesc, -⟩ := h
  rintro ⟨ε, hε, hmin⟩
  have hhalf : 0 < ε / 2 := by linarith
  have habs : |ε / 2| < ε := by
    rw [abs_of_pos hhalf]
    linarith
  have ht : ε / 2 ≠ 0 := ne_of_gt hhalf
  have hbox : InBox ε (modeDisplacement i (ε / 2)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [modeDisplacement] using habs
    · simpa [modeDisplacement, hj] using hε
  have hvne : modeDisplacement i (ε / 2) ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero i
    simp [modeDisplacement] at hcoord
    linarith
  have hup := hmin _ hvne hbox
  have hdown := hdesc (ε / 2) ht
  linarith

/-- A positive definite Hessian has no negative modes.

正定 Hessian 没有负模。 -/
theorem negativeModeCount_eq_zero_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) : M.negativeModeCount = 0 := by
  have hempty : (univ.filter (fun i => M.curvature i < 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    linarith [h i]
  simp [negativeModeCount, hempty]

/-- A positive definite Hessian does not have the transition-state spectrum, so
the two card classes are disjoint.

正定 Hessian 不具有过渡态谱，因此卡片的两类互斥。 -/
theorem not_hasTransitionStateSpectrum_of_positiveDefinite (M : StationaryModel n)
    (h : M.IsPositiveDefinite) : ¬ M.HasTransitionStateSpectrum := by
  rintro ⟨-, hcard⟩
  have h0 := negativeModeCount_eq_zero_of_positiveDefinite M h
  omega

/-- Two or more negative modes do not give the transition-state spectrum.

两个及以上负模不构成过渡态谱。 -/
theorem not_hasTransitionStateSpectrum_of_two_le (M : StationaryModel n)
    (h : 2 ≤ M.negativeModeCount) : ¬ M.HasTransitionStateSpectrum := by
  rintro ⟨-, hcard⟩
  omega

/-- If the Hessian is nonsingular and has exactly one negative eigenvalue, that
mode is unique and every other eigenvalue is strictly positive.

若 Hessian 非奇异且恰有一个负本征值，则该模唯一，其余本征值均严格为正。 -/
theorem exists_unique_negativeMode (M : StationaryModel n)
    (hns : M.IsNonsingular) (hcard : M.negativeModeCount = 1) :
    ∃ i₀, M.curvature i₀ < 0 ∧ ∀ j, j ≠ i₀ → 0 < M.curvature j := by
  have hpos : 0 < M.negativeModeCount := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  have hi₀neg : M.curvature i₀ < 0 := (Finset.mem_filter.mp hi₀).2
  refine ⟨i₀, hi₀neg, ?_⟩
  intro j hj
  have hjnlt : ¬ M.curvature j < 0 := by
    intro hjneg
    have hsub : ({i₀, j} : Finset (Fin n)) ⊆ univ.filter (fun i => M.curvature i < 0) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀neg⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjneg⟩
    have h2 : ({i₀, j} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hj)
    have hle := Finset.card_le_card hsub
    have hcard' : (univ.filter (fun i => M.curvature i < 0)).card = 1 := hcard
    rw [h2, hcard'] at hle
    omega
  rcases lt_trichotomy (M.curvature j) 0 with hlt | heq | hgt
  · exact absurd hlt hjnlt
  · exact absurd heq (hns j)
  · exact hgt

/-- An index-one nonsingular Hessian gives a first-order saddle point: the
unique negative mode is a descent direction in both senses, and the energy
strictly increases in the transverse hyperplane.

非奇异且指数为 1 的 Hessian 给出一阶鞍点：唯一的负模在两个方向上都是下降方向，
而横截超平面上的能量严格升高。 -/
theorem isFirstOrderSaddle_of_transitionStateSpectrum (M : StationaryModel n)
    (hns : M.IsNonsingular) (hcard : M.negativeModeCount = 1) :
    M.IsFirstOrderSaddle := by
  obtain ⟨i₀, hi₀neg, hpos⟩ := exists_unique_negativeMode M hns hcard
  refine ⟨i₀, ?_, ?_⟩
  · intro t ht
    rw [potential_add, directionalCurvature_modeDisplacement]
    have hterm : M.curvature i₀ * t ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hi₀neg (sq_pos_of_ne_zero ht)
    have hprod : (1 / 2 : ℝ) * (M.curvature i₀ * t ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) hterm
    linarith
  · intro v hv hv0
    rw [potential_add]
    have hsum : M.directionalCurvature v = ∑ j ∈ (univ.erase i₀), M.curvature j * v j ^ 2 := by
      unfold directionalCurvature
      rw [← Finset.sum_erase_add (s := (univ : Finset (Fin n)))
        (f := fun j => M.curvature j * v j ^ 2) (Finset.mem_univ i₀)]
      simp [hv0]
    have hnonneg : ∀ j ∈ (univ.erase i₀ : Finset (Fin n)),
        0 ≤ M.curvature j * v j ^ 2 := by
      intro j hj
      exact mul_nonneg (le_of_lt (hpos j (Finset.ne_of_mem_erase hj))) (sq_nonneg _)
    have hex : ∃ j ∈ (univ.erase i₀ : Finset (Fin n)), v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      funext j
      by_cases hj : j = i₀
      · subst hj
        exact hv0
      · exact hcon j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    obtain ⟨j₀, hj₀mem, hvj₀⟩ := hex
    have hsingle : 0 < M.curvature j₀ * v j₀ ^ 2 :=
      mul_pos (hpos j₀ (Finset.ne_of_mem_erase hj₀mem)) (sq_pos_of_ne_zero hvj₀)
    have hle := Finset.single_le_sum hnonneg hj₀mem
    have hpossum : 0 < ∑ j ∈ (univ.erase i₀),
        M.curvature j * v j ^ 2 := by
      linarith
    rw [hsum]
    have hprod : 0 < (1 / 2 : ℝ) *
        ∑ j ∈ (univ.erase i₀), M.curvature j * v j ^ 2 :=
      mul_pos (by norm_num) hpossum
    linarith

/-- Zero or two-or-more negative eigenvalues require a separate classification:
such a spectrum is neither positive definite nor the transition-state spectrum.

零模或两个及以上负本征值需要另行分类：这样的谱既不是正定谱，也不是过渡态谱。 -/
theorem not_classified_of_flatOrMulti (M : StationaryModel n)
    (h : (M.negativeModeCount = 0 ∧ ¬ M.IsPositiveDefinite) ∨ 2 ≤ M.negativeModeCount) :
    ¬ (M.IsPositiveDefinite ∨ M.HasTransitionStateSpectrum) := by
  rintro (hpd | hts)
  · rcases h with ⟨-, hnpd⟩ | h2
    · exact hnpd hpd
    · have h0 := negativeModeCount_eq_zero_of_positiveDefinite M hpd
      omega
  · rcases h with ⟨h0, -⟩ | h2
    · obtain ⟨-, hcard⟩ := hts
      omega
    · exact not_hasTransitionStateSpectrum_of_two_le M h2 hts

/-- **Stationary-point classification (umbrella).**  At the stationary geometry
`∇U(q₀) = 0`; a positive definite Hessian makes `q₀` a local minimum; a
nonsingular index-one Hessian makes `q₀` a first-order saddle point; a negative
mode excludes a local minimum; and the two card classes are disjoint.

**驻点分类（总述定理）。** 在驻点几何处 `∇U(q₀) = 0`；正定 Hessian 使 `q₀`
成为局部极小点；非奇异且指数为 1 的 Hessian 使 `q₀` 成为一阶鞍点；存在负模排除
局部极小点；卡片的两类互斥。 -/
theorem stationaryPointClassification (M : StationaryModel n) :
    M.IsStationaryAt M.geometry ∧
      (M.IsPositiveDefinite → M.IsLocalMinimum) ∧
      (M.HasTransitionStateSpectrum → M.IsFirstOrderSaddle) ∧
      (0 < M.negativeModeCount → ¬ M.IsLocalMinimum) ∧
      (M.IsPositiveDefinite → ¬ M.HasTransitionStateSpectrum) :=
  ⟨isStationaryAt_geometry M,
    fun h => isLocalMinimum_of_positiveDefinite M h,
    fun h => isFirstOrderSaddle_of_transitionStateSpectrum M h.1 h.2,
    fun h => not_isLocalMinimum_of_negativeModeCount_pos M h,
    fun h => not_hasTransitionStateSpectrum_of_positiveDefinite M h⟩

end StationaryModel

end PESStat
