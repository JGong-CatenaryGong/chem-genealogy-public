import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 关系桥引理：归一化嵌入、曲率转移与识别性转移 / Bridge lemmas

【中文】本模块证明：
1. `ChemRelation.normModel_bridge`：`normModel` 满足规范化符号映射；
2. `ChemRelation.emission_normModel`：左端归一化发射等于右端轨迹除以 `a_f+a_s`；
3. `ChemRelation.curvature_normModel_formula`：左端曲率不变量在嵌入后等于
   `a_f a_s (λ_f-λ_s)^2/(a_f+a_s)^2`；`ChemRelation.curvature_normModel_pos` 给出其严格正性；
4. `ChemRelation.toTwoExp_admissible` 与 `ChemRelation.trace_toTwoExp`：左端有序二环境模型
   重新编码为右端可容许双指数参数，且轨迹逐点相同；
5. `ChemRelation.orderedTwoEnv_identifiable`：由右端主定理 `DECAYID.main_uniqueness`
   得到左端有序二环境子类的参数可识别性。

[English] This module proves:
1. `ChemRelation.normModel_bridge`: `normModel` satisfies the normalization symbol mapping;
2. `ChemRelation.emission_normModel`: the left normalized emission equals the right trace
   divided by `a_f+a_s`;
3. `ChemRelation.curvature_normModel_formula`: the left curvature invariant after embedding equals
   `a_f a_s (λ_f-λ_s)^2/(a_f+a_s)^2`; `ChemRelation.curvature_normModel_pos` gives strict positivity;
4. `ChemRelation.toTwoExp_admissible` and `ChemRelation.trace_toTwoExp`: an ordered left
   two-environment model re-encodes as right admissible two-exponential parameters with pointwise
   identical traces;
5. `ChemRelation.orderedTwoEnv_identifiable`: the right main theorem `DECAYID.main_uniqueness`
   yields parameter identifiability for the left ordered two-environment subclass.
-/

noncomputable section

open Classical
open scoped BigOperators

namespace ChemRelation

/-- 规范化符号映射由 `normModel` 逐项满足。 -/
theorem normModel_bridge (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    NormalizationBridge p (normModel p hp) := by
  unfold NormalizationBridge normModel
  simp

/-- 左端归一化发射等于右端轨迹除以总振幅 `a_f + a_s`。
    
    The left normalized emission equals the right trace divided by the total amplitude. -/
theorem emission_normModel (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) (t : ℝ) :
    AIEHET.emission (normModel p hp) t =
      DECAYID.trace p t / (p.af + p.as) := by
  unfold AIEHET.emission DECAYID.trace normModel
  rw [Fin.sum_univ_two]
  simp
  field_simp

/-- 右端轨迹等于总振幅乘以左端归一化发射：桥的等价乘回形式。 -/
theorem trace_eq_scale_mul_emission (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) (t : ℝ) :
    DECAYID.trace p t =
      (p.af + p.as) * AIEHET.emission (normModel p hp) t := by
  have hS : p.af + p.as ≠ 0 := ne_of_gt (add_pos hp.1 hp.2.1)
  rw [emission_normModel p hp t]
  field_simp

/-- 嵌入后左端曲率不变量的显式公式：
    `Var_w(λ) = a_f a_s (λ_f - λ_s)^2 / (a_f + a_s)^2`。 -/
theorem curvature_normModel_formula (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    AIEHET.curvatureInvariant (normModel p hp) =
      p.af * p.as * (p.lf - p.ls) ^ 2 / (p.af + p.as) ^ 2 := by
  rw [AIEHET.curvatureInvariant_eq_weightedVariance]
  rw [AIEHET.weightedVariance_eq]
  unfold AIEHET.secondMoment AIEHET.meanRate normModel
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  field_simp
  ring

/-- 嵌入后左端曲率不变量严格为正：右端严格有序速率正是左端严格异质性判据的
    非退化情形。 -/
theorem curvature_normModel_pos (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    0 < AIEHET.curvatureInvariant (normModel p hp) := by
  have hdist : ∃ i j : Fin 2, (normModel p hp).rate i ≠ (normModel p hp).rate j := by
    refine ⟨0, 1, ?_⟩
    simp [normModel]
    linarith [hp.2.2.2]
  exact (AIEHET.curvatureInvariant_pos_iff_distinct_rates (normModel p hp)).2 hdist

/-- 右端可容许参数的规范化嵌入落在左端有序二环境交集中。 -/
theorem orderedTwoEnv_normModel (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    OrderedTwoEnv (normModel p hp) := by
  unfold OrderedTwoEnv normModel
  simp
  exact ⟨hp.2.2.1, hp.2.2.2⟩

/-- 左端有序二环境模型重新编码后满足右端可容许性。 -/
theorem toTwoExp_admissible (M : AIEHET.DecayModel (Fin 2)) (hM : OrderedTwoEnv M) :
    DECAYID.Admissible (toTwoExp M) := by
  unfold DECAYID.Admissible toTwoExp
  exact ⟨M.w_pos 0, M.w_pos 1, hM.1, hM.2⟩

/-- 左端有序二环境模型的发射轨迹等于其右端重编码的轨迹。 -/
theorem trace_toTwoExp (M : AIEHET.DecayModel (Fin 2)) (t : ℝ) :
    DECAYID.trace (toTwoExp M) t = AIEHET.emission M t := by
  unfold DECAYID.trace AIEHET.emission toTwoExp
  rw [Fin.sum_univ_two]

/-- 由右端主定理转移得到左端有序二环境子类的参数可识别性：
    若两个有序二环境模型的完整轨迹相同，则它们的权重与速率逐项相同。 -/
theorem orderedTwoEnv_identifiable
    (M N : AIEHET.DecayModel (Fin 2))
    (hM : OrderedTwoEnv M) (hN : OrderedTwoEnv N)
    (h : ∀ t : ℝ, 0 ≤ t → AIEHET.emission M t = AIEHET.emission N t) :
    M.w 0 = N.w 0 ∧ M.w 1 = N.w 1 ∧ M.rate 0 = N.rate 0 ∧ M.rate 1 = N.rate 1 := by
  have htr : ∀ t : ℝ, 0 ≤ t → DECAYID.trace (toTwoExp M) t = DECAYID.trace (toTwoExp N) t := by
    intro t ht
    rw [trace_toTwoExp, trace_toTwoExp]
    exact h t ht
  have heq : toTwoExp M = toTwoExp N :=
    DECAYID.main_uniqueness (toTwoExp_admissible M hM) (toTwoExp_admissible N hN) htr
  have h1 : M.w 0 = N.w 0 := by
    simpa [toTwoExp] using congrArg (fun p : DECAYID.TwoExp => p.af) heq
  have h2 : M.w 1 = N.w 1 := by
    simpa [toTwoExp] using congrArg (fun p : DECAYID.TwoExp => p.as) heq
  have h3 : M.rate 0 = N.rate 0 := by
    simpa [toTwoExp] using congrArg (fun p : DECAYID.TwoExp => p.lf) heq
  have h4 : M.rate 1 = N.rate 1 := by
    simpa [toTwoExp] using congrArg (fun p : DECAYID.TwoExp => p.ls) heq
  exact ⟨h1, h2, h3, h4⟩

end ChemRelation

end
