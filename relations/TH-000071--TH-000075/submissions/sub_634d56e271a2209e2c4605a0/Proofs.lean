/-
  Proofs of the EDEN ⟷ PESStat relation.

  EDEN ⟷ PESStat 关系的证明。
-/
import Statements

noncomputable section
open scoped BigOperators

namespace ChemRelation

open PESStat

/-- ① 一阶平衡：由 `hasDerivAt_linePotential` 在 `t = 0` 处的导数直接得到。

    ① First-order balance: direct from `hasDerivAt_linePotential` at `t = 0`. -/
theorem forceBalanced {n : ℕ} (M : StationaryModel n) : ForceBalanced M := by
  intro v
  have hfun : directionalEnergy M v = fun s => M.potential (M.geometry + fun j => s * v j) := rfl
  rw [hfun]
  simpa using (StationaryModel.hasDerivAt_linePotential M v 0).deriv

theorem balanceStatement_proof (n : ℕ) (M : StationaryModel n) : balanceStatement n M :=
  forceBalanced M

/-- ② 模态能量是精确的二次式：对 `λᵢ t²` 之外的求和项逐一消去。

    ② The mode energy is exactly quadratic: every summand except `λᵢ t²`
    vanishes. -/
theorem modeEnergy_sub {n : ℕ} (M : StationaryModel n) (i : Fin n) (t : ℝ) :
    modeEnergy M i t - M.level = (1 / 2) * M.curvature i * t ^ 2 := by
  unfold modeEnergy
  rw [StationaryModel.potential_add, StationaryModel.directionalCurvature_modeDisplacement]
  ring

theorem modeEnergyStatement_proof {n : ℕ} (M : StationaryModel n) :
    modeEnergyStatement M :=
  fun i t => modeEnergy_sub M i t

/-- ③ 负曲率给出显式下降方向。

    ③ A negative curvature gives an explicit descent direction. -/
theorem descent {n : ℕ} (M : StationaryModel n) (i : Fin n) (h : M.curvature i < 0)
    (t : ℝ) (ht : t ≠ 0) : modeEnergy M i t < M.level := by
  have hsq : 0 < t ^ 2 := by positivity
  have hneg : (1 / 2) * M.curvature i * t ^ 2 < 0 := by nlinarith [hsq, h]
  have := modeEnergy_sub M i t
  linarith

theorem descentStatement_proof {n : ℕ} (M : StationaryModel n) : descentStatement M :=
  fun i h t ht => descent M i h t ht

/-- ④ 一阶平衡不足以排除极小点：负本征值由 PESStat 的
    `not_isLocalMinimum_of_negativeMode` 处理。

    ④ First-order balance cannot exclude a minimum: the negative eigenvalue is
    handled by PESStat's `not_isLocalMinimum_of_negativeMode`. -/
theorem insufficiency {n : ℕ} (M : StationaryModel n) :
    ForceBalanced M → (∃ i : Fin n, M.curvature i < 0) → ¬ M.IsLocalMinimum :=
  fun _ hneg => PESStat.StationaryModel.not_isLocalMinimum_of_negativeMode M hneg

theorem insufficiencyStatement_proof {n : ℕ} (M : StationaryModel n) :
    insufficiencyStatement M :=
  insufficiency M

/-- ⑤ 二阶数据足以判定极小点：PESStat 的正定分类。

    ⑤ Second-order data suffices for a minimum: PESStat's positive-definite
    classification. -/
theorem classification {n : ℕ} (M : StationaryModel n) :
    M.IsPositiveDefinite → M.IsLocalMinimum :=
  fun h => PESStat.positiveDefinite_isLocalMinimum M h

theorem classificationStatement_proof {n : ℕ} (M : StationaryModel n) :
    classificationStatement M :=
  classification M

/-- 主命题。

    The main proposition. -/
theorem Result_proof (n : ℕ) (M : StationaryModel n) : Result n M :=
  ⟨balanceStatement_proof n M, modeEnergyStatement_proof M, descentStatement_proof M,
    insufficiencyStatement_proof M, classificationStatement_proof M⟩

/-- 见证：鞍点模型曲率为 `(1, -1)`，沿第二个模态下降 `1/2`，故不是极小点；
    极小点模型曲率为 `(1, 2)`，正定。

    Witness: the saddle model has curvature `(1, -1)` and drops by `1/2` along
    the second mode, so it is not a minimum; the minimum model has curvature
    `(1, 2)` and is positive definite. -/
theorem witness : witnessStatement := by
  refine ⟨forceBalanced ⟨0, 0, ![1, -1]⟩, ?_, ?_, ?_, ?_⟩
  · rw [modeEnergy_sub]
    norm_num
  · apply insufficiency
    · exact forceBalanced _
    · exact ⟨1, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num
  · exact classification _ (fun i => by fin_cases i <;> norm_num)

end ChemRelation
