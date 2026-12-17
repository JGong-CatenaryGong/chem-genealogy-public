import Proofs.Bridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# 关系主声明与边界见证 / Main relation statement and boundary witnesses

【中文】在声明的候选空间（右端有序双指数模型与左端二环境归一化模型的交集）内，
本文件证明主声明 `ChemRelation.Result`：
* 右端任一可容许参数经 `ChemRelation.normModel` 嵌入左端后，其归一化发射等于右端轨迹
  除以总振幅，左端曲率不变量等于 `a_f a_s (λ_f-λ_s)^2/(a_f+a_s)^2 > 0`，且落于左端
  有序二环境交集；
* 左端任一有序二环境模型经 `ChemRelation.toTwoExp` 重编码为右端可容许参数且轨迹逐点相同；
* 由右端主定理 `DECAYID.main_uniqueness` 推出左端有序二环境子类的参数可识别性。

非空具体见证由 `ChemRelation.witness_Result` 给出。边界引理记录：未归一化的右端轨迹
（`a_f+a_s ≠ 1`）不属于左端归一化发射类（`ChemRelation.raw_trace_not_left_normalized`）；
归一化桥不保留总振幅（`ChemRelation.witness_scale_loss`）；左端自身接受但不在右端参数域内
的零速率见证（`ChemRelation.zeroRate_witness_not_overlap`）。

[English] Inside the declared candidate space (the intersection of the right ordered
two-exponential model and the left two-environment normalized model), this file proves the main
declaration `ChemRelation.Result`:
* any right admissible parameter embedded left through `ChemRelation.normModel` has normalized
  emission equal to the right trace divided by the total amplitude, left curvature invariant equal
  to `a_f a_s (λ_f-λ_s)^2/(a_f+a_s)^2 > 0`, and lands in the left ordered two-environment overlap;
* any ordered left two-environment model re-encodes through `ChemRelation.toTwoExp` into right
  admissible parameters with pointwise identical traces;
* the right main theorem `DECAYID.main_uniqueness` yields parameter identifiability for the left
  ordered two-environment subclass.

The nonempty concrete witness is `ChemRelation.witness_Result`. Boundary lemmas record that an
unnormalized right trace (`a_f+a_s ≠ 1`) is not in the left normalized-emission class
(`ChemRelation.raw_trace_not_left_normalized`); the normalization bridge does not retain the total
amplitude (`ChemRelation.witness_scale_loss`); and the left accepts a zero-rate witness that is not
in the right parameter domain (`ChemRelation.zeroRate_witness_not_overlap`).
-/

noncomputable section

open Classical
open scoped BigOperators

namespace ChemRelation

/-- 主声明：右端有序双指数与左端二环境归一化模型在候选空间内的条件组合。
    
    Main statement: conditional composition of the right ordered two-exponential theory and
    the left two-environment normalized model inside the candidate space. -/
theorem Result :
    (∀ (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p),
      (∀ t : ℝ, AIEHET.emission (normModel p hp) t =
        DECAYID.trace p t / (p.af + p.as)) ∧
      (AIEHET.curvatureInvariant (normModel p hp) =
        p.af * p.as * (p.lf - p.ls) ^ 2 / (p.af + p.as) ^ 2) ∧
      0 < AIEHET.curvatureInvariant (normModel p hp) ∧
      OrderedTwoEnv (normModel p hp)) ∧
    (∀ (M : AIEHET.DecayModel (Fin 2)), OrderedTwoEnv M →
      DECAYID.Admissible (toTwoExp M) ∧
      (∀ t : ℝ, DECAYID.trace (toTwoExp M) t = AIEHET.emission M t)) ∧
    (∀ (M N : AIEHET.DecayModel (Fin 2)),
      OrderedTwoEnv M → OrderedTwoEnv N →
      (∀ t : ℝ, 0 ≤ t → AIEHET.emission M t = AIEHET.emission N t) →
      M.w 0 = N.w 0 ∧ M.w 1 = N.w 1 ∧ M.rate 0 = N.rate 0 ∧ M.rate 1 = N.rate 1) := by
  constructor
  · intro p hp
    exact ⟨emission_normModel p hp, curvature_normModel_formula p hp,
      curvature_normModel_pos p hp, orderedTwoEnv_normModel p hp⟩
  constructor
  · intro M hM
    exact ⟨toTwoExp_admissible M hM, fun t => trace_toTwoExp M t⟩
  · intro M N hM hN h
    exact orderedTwoEnv_identifiable M N hM hN h

/-- 右端见证参数 `(a_f,a_s,λ_f,λ_s)=(2,1,3,1)` 的缩放版本 `(4,2,3,1)`，
    用于展示归一化桥丢失总振幅。 -/
noncomputable def witnessScaled : DECAYID.TwoExp :=
  { af := 4, as := 2, lf := 3, ls := 1 }

theorem witnessScaled_admissible : DECAYID.Admissible witnessScaled := by
  norm_num [DECAYID.Admissible, witnessScaled]

/-- 非空具体见证：右端 `DECAYID.witness = (2,1,3,1)` 嵌入左端后曲率不变量为 `8/9 > 0`，
    落入有序二环境交集，且左端归一化发射在 `t=0` 为 `1`；右端重编码与左端发射逐点相同。 -/
theorem witness_Result :
    DECAYID.Admissible DECAYID.witness ∧
    AIEHET.emission (normModel DECAYID.witness DECAYID.witness_admissible) 0 = 1 ∧
    AIEHET.curvatureInvariant (normModel DECAYID.witness DECAYID.witness_admissible) =
      (8 : ℝ) / 9 ∧
    0 < AIEHET.curvatureInvariant (normModel DECAYID.witness DECAYID.witness_admissible) ∧
    OrderedTwoEnv (normModel DECAYID.witness DECAYID.witness_admissible) ∧
    (∀ t : ℝ,
      DECAYID.trace (toTwoExp (normModel DECAYID.witness DECAYID.witness_admissible)) t =
        AIEHET.emission (normModel DECAYID.witness DECAYID.witness_admissible) t) := by
  have hmain := Result.1 DECAYID.witness DECAYID.witness_admissible
  refine ⟨DECAYID.witness_admissible, ?_, ?_, hmain.2.2.1, hmain.2.2.2, ?_⟩
  · exact AIEHET.emission_zero _
  · rw [hmain.2.1]
    norm_num [DECAYID.witness]
  · intro t
    rw [trace_toTwoExp]

/-- 归一化边界：右端轨迹本身只有在 `a_f+a_s=1` 时才可能等于任一左端归一化发射；
    若 `a_f+a_s ≠ 1`，原始的右端轨迹不属于左端 `emission` 类。这记录了规范化桥不可省略。 -/
theorem raw_trace_not_left_normalized
    {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι)
    (p : DECAYID.TwoExp)
    (hS : p.af + p.as ≠ 1) :
    ¬ (∀ t : ℝ, AIEHET.emission M t = DECAYID.trace p t) := by
  intro h
  have h0 := h 0
  have hleft : AIEHET.emission M 0 = 1 := AIEHET.emission_zero M
  have hright : DECAYID.trace p 0 = p.af + p.as := by
    unfold DECAYID.trace
    simp
  rw [hleft, hright] at h0
  exact hS h0.symm

/-- 具体归一化边界实例：右端见证 `(2,1,3,1)` 的原始轨迹（`I(0)=3`）不等于任何左端归一化发射。 -/
theorem witness_raw_trace_not_left_normalized
    {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) :
    ¬ (∀ t : ℝ, AIEHET.emission M t = DECAYID.trace DECAYID.witness t) := by
  apply raw_trace_not_left_normalized M DECAYID.witness
  norm_num [DECAYID.witness]

/-- 归一化桥的尺度损失：`(2,1,3,1)` 与 `(4,2,3,1)` 有相同的左端归一化发射，
    但原始右端轨迹不同（在 `t=0` 分别为 `3` 与 `6`）。因此左端模型不能恢复右端总振幅。 -/
theorem witness_scale_loss :
    (∀ t : ℝ,
      AIEHET.emission (normModel DECAYID.witness DECAYID.witness_admissible) t =
        AIEHET.emission (normModel witnessScaled witnessScaled_admissible) t) ∧
    DECAYID.trace DECAYID.witness 0 ≠ DECAYID.trace witnessScaled 0 := by
  constructor
  · intro t
    rw [emission_normModel, emission_normModel]
    unfold DECAYID.trace DECAYID.witness witnessScaled
    field_simp
    ring
  · unfold DECAYID.trace DECAYID.witness witnessScaled
    norm_num

/-- 左端自身接受但不在右端参数域内的点：`AIEHET.witnessHeterogeneous` 含一个零速率，
    因此不满足 `OrderedTwoEnv`（右端 `Admissible` 要求 `0 < λ_s`）。 -/
theorem zeroRate_witness_not_overlap :
    AIEHET.witnessHeterogeneous.rate 0 = 0 ∧
    ¬ OrderedTwoEnv AIEHET.witnessHeterogeneous := by
  constructor
  · simp [AIEHET.witnessHeterogeneous]
  · intro h
    have h0 : AIEHET.witnessHeterogeneous.rate 0 = 0 := by
      simp [AIEHET.witnessHeterogeneous]
    have h1 : AIEHET.witnessHeterogeneous.rate 1 = 2 := by
      simp [AIEHET.witnessHeterogeneous]
    have h3 : AIEHET.witnessHeterogeneous.rate 1 <
        AIEHET.witnessHeterogeneous.rate 0 := h.2
    rw [h1, h0] at h3
    norm_num at h3

end ChemRelation

end
