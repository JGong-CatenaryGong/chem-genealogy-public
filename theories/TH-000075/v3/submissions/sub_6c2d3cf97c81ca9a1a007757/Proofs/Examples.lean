/-
  TH-000075 — concrete witnesses for the classification.

  Four two-mode quadratic surfaces at the origin: a minimum `(1, 2)`, a
  first-order saddle `(1, -1)`, a maximum `(-1, -2)`, and a flat surface
  `(0, 1)`.  They witness that the classification is non-vacuous and that
  stationarity alone decides nothing: the same stationary geometry with the same
  vanishing gradient can be a local minimum, a transition state, or neither.

  TH-000075 —— 分类的具体见证。

  原点处的四个二模二次势能面：极小点 `(1, 2)`、一阶鞍点 `(1, -1)`、极大点
  `(-1, -2)` 与平坦面 `(0, 1)`。它们见证分类非空，且仅有驻点条件不能判定任何
  东西：同一驻点几何、同样为零的梯度，可以是局部极小点、过渡态，或两者都不是。
-/
import Proofs.Curvature
import Proofs.Spectrum

namespace PESStat

namespace StationaryModel

/-- Two-mode minimum witness: curvatures `(1, 2)` at the origin.

二模极小点见证：原点处曲率为 `(1, 2)`。 -/
def minimumExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![1, 2]

/-- Two-mode first-order saddle witness: curvatures `(1, -1)` at the origin.

二模一阶鞍点见证：原点处曲率为 `(1, -1)`。 -/
def saddleExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![1, -1]

/-- Two-mode maximum witness: curvatures `(-1, -2)` at the origin.

二模极大点见证：原点处曲率为 `(-1, -2)`。 -/
def maximumExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![-1, -2]

/-- Two-mode flat witness: curvatures `(0, 1)` at the origin, with a zero mode
along the first coordinate.

二模平坦见证：原点处曲率为 `(0, 1)`，沿第一个坐标存在零模。 -/
def flatExample : StationaryModel 2 where
  level := 0
  geometry := fun _ => 0
  curvature := ![0, 1]

theorem minimumExample_positiveDefinite : minimumExample.IsPositiveDefinite := by
  intro i
  fin_cases i <;> norm_num [minimumExample]

theorem minimumExample_isLocalMinimum : minimumExample.IsLocalMinimum :=
  isLocalMinimum_of_positiveDefinite minimumExample minimumExample_positiveDefinite

theorem saddleExample_transitionStateSpectrum : saddleExample.HasTransitionStateSpectrum := by
  constructor
  · intro i
    fin_cases i <;> norm_num [saddleExample]
  · have hmem : ∀ i : Fin 2,
        (i ∈ Finset.univ.filter (fun j : Fin 2 => saddleExample.curvature j < 0)) ↔ i = 1 := by
      intro i
      fin_cases i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        norm_num [saddleExample]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        norm_num [saddleExample]
    have h : (Finset.univ.filter (fun i : Fin 2 => saddleExample.curvature i < 0)) = {1} := by
      ext i
      rw [hmem i]
      simp
    simp [negativeModeCount, h]

theorem saddleExample_isFirstOrderSaddle : saddleExample.IsFirstOrderSaddle :=
  isFirstOrderSaddle_of_transitionStateSpectrum saddleExample
    saddleExample_transitionStateSpectrum.1 saddleExample_transitionStateSpectrum.2

theorem saddleExample_not_isLocalMinimum : ¬ saddleExample.IsLocalMinimum :=
  not_isLocalMinimum_of_negativeMode saddleExample ⟨1, by norm_num [saddleExample]⟩

theorem saddleExample_hasImaginaryFrequency :
    ∃ i : Fin 2,
      IsImaginaryFrequency (saddleExample.curvature i) ∧
      ¬ HasRealHarmonicFrequency (saddleExample.curvature i) :=
  ⟨1, negativeCurvature_imaginaryFrequency saddleExample 1 (by norm_num [saddleExample])⟩

theorem maximumExample_negativeDefinite : ∀ i : Fin 2, maximumExample.curvature i < 0 := by
  intro i
  fin_cases i <;> norm_num [maximumExample]

theorem maximumExample_isLocalMaximum : maximumExample.IsLocalMaximum :=
  isLocalMaximum_of_negativeDefinite maximumExample maximumExample_negativeDefinite

theorem maximumExample_not_isLocalMinimum : ¬ maximumExample.IsLocalMinimum :=
  not_isLocalMinimum_of_negativeMode maximumExample ⟨0, by norm_num [maximumExample]⟩

theorem maximumExample_not_firstOrderSaddle : ¬ maximumExample.IsFirstOrderSaddle := by
  rintro ⟨i, -, htrans⟩
  have hex : ∃ j : Fin 2, j ≠ i := by
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨j, hj⟩ := hex
  have hvne : modeDisplacement j 1 ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero j
    simp [modeDisplacement] at hcoord
  have hzeroi : modeDisplacement j 1 i = 0 := by
    simp [modeDisplacement, Ne.symm hj]
  have hup := htrans _ hvne hzeroi
  rw [potential_add, directionalCurvature_modeDisplacement] at hup
  have hneg : maximumExample.curvature j < 0 := maximumExample_negativeDefinite j
  have hprod : (1 / 2 : ℝ) * (maximumExample.curvature j * 1 ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (by simpa using hneg)
  linarith

theorem flatExample_not_positiveDefinite : ¬ flatExample.IsPositiveDefinite := by
  intro h
  have h0 := h 0
  norm_num [flatExample] at h0

theorem flatExample_negativeModeCount_zero : flatExample.negativeModeCount = 0 := by
  have hmem : ∀ i : Fin 2,
      ¬ (i ∈ Finset.univ.filter (fun j : Fin 2 => flatExample.curvature j < 0)) := by
    intro i
    fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      norm_num [flatExample]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      norm_num [flatExample]
  have h : (Finset.univ.filter (fun i : Fin 2 => flatExample.curvature i < 0)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    simpa [Finset.mem_filter] using hmem i
  simp [negativeModeCount, h]

theorem flatExample_not_classified :
    ¬ (flatExample.IsPositiveDefinite ∨ flatExample.HasTransitionStateSpectrum) :=
  not_classified_of_flatOrMulti flatExample
    (Or.inl ⟨flatExample_negativeModeCount_zero, flatExample_not_positiveDefinite⟩)

/-- **Stationarity alone is insufficient.**  The minimum witness and the maximum
witness share the same stationary geometry `q₀ = 0` with vanishing gradient, yet
one is a local minimum and the other is neither a local minimum nor a
first-order saddle point, so the stationarity condition `∇U(q₀) = 0` alone
establishes neither a minimum nor a transition state.

**仅有驻点条件不足。** 极小点见证与极大点见证共享同一驻点几何 `q₀ = 0` 与为零的
梯度，但一个为局部极小点，另一个既不是局部极小点也不是一阶鞍点；因此仅有驻点条件
`∇U(q₀) = 0` 既不能判定极小点，也不能判定过渡态。 -/
theorem stationarity_alone_insufficient :
    minimumExample.IsStationaryAt minimumExample.geometry ∧
      maximumExample.IsStationaryAt maximumExample.geometry ∧
      minimumExample.IsLocalMinimum ∧
      ¬ maximumExample.IsLocalMinimum ∧
      ¬ maximumExample.IsFirstOrderSaddle :=
  ⟨isStationaryAt_geometry minimumExample, isStationaryAt_geometry maximumExample,
    minimumExample_isLocalMinimum, maximumExample_not_isLocalMinimum,
    maximumExample_not_firstOrderSaddle⟩

end StationaryModel

end PESStat
