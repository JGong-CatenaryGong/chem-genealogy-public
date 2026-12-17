/-
  Statements, non-empty concrete witness and compatibility boundary lemmas for
  the relation between TH-000255 (AIEHET) and TH-000097 (FLTMOM).

  TH-000255 与 TH-000097 关系的声明、非空具体见证与相容性边界引理。
-/
import Proofs
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false

noncomputable section

open Classical
open scoped BigOperators

namespace ChemRelation

/-- **Primary relation declaration.**  For every finite nonnegative
multiexponential decay `M : FLTMOM.MultiexponentialDecay n`, the decoded
left-hand model `ChemRelation.bridgeModel M` on the positive-amplitude support
has weights `a_i / A` and rates `1 / τ_i`, reproduces the right intensity up
to the overall amplitude `A`, identifies the left initial slope/curvature with
the reciprocal-lifetime moments, realizes the right integral lifetimes `τ_A`,
`τ_I` as the integral moments of the left normalized trace, and has its
curvature-heterogeneity criterion equivalent to the right strict/equality
lifetime-ordering criterion.

**主关系声明。** 对任意有限非负多指数衰减 `M : FLTMOM.MultiexponentialDecay n`，
正振幅支撑集上解码得到的左侧模型 `ChemRelation.bridgeModel M`（权重 `a_i / A`、
速率 `1 / τ_i`）在相差总振幅 `A` 的意义下重现右侧强度，把左侧初始斜率/曲率
识别为倒数寿命的矩，把右侧积分寿命 `τ_A`、`τ_I` 实现为左侧归一化轨迹的积分矩，
并使左侧曲率异质性判据等价于右侧寿命次序的严格/等号判据。 -/
theorem Result {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    ResultStatement M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bridgePremise_holds M
  · exact fun t => intensity_eq_amplitude_mul_emission M t
  · exact AIEHET.emission_zero (bridgeModel M)
  · exact AIEHET.initialSlope_eq (bridgeModel M)
  · exact AIEHET.initialCurvature_eq (bridgeModel M)
  · exact meanRate_bridgeModel M
  · exact secondMoment_bridgeModel M
  · exact integral_emission_eq_tauA M
  · exact integral_mul_emission_eq_secondMoment_div M
  · exact tauI_eq_emission_ratio M
  · exact curvature_nonnegative_bridgeModel M
  · exact curvature_pos_iff_tau_strict M
  · exact curvature_eq_zero_iff_tau_eq M
  · exact curvature_pos_iff_distinct_lifetimes M
  · exact curvature_pos_iff_not_uniform M

namespace Witness

/-- Concrete non-empty witness: the right interface's two-component example
`FLTMOM.twoComponentExample` (`a = (1,1)`, `τ = (1,2)`), for which
`τ_A = 3/2 < 5/3 = τ_I`.

具体非空见证：右接口的双组分示例 `FLTMOM.twoComponentExample`
（`a=(1,1)`、`τ=(1,2)`），其中 `τ_A=3/2 < 5/3=τ_I`。 -/
theorem witness_Result :
    ResultStatement FLTMOM.twoComponentExample :=
  Result FLTMOM.twoComponentExample

/-- The decoded witness mean rate: `(1/2)(1) + (1/2)(1/2) = 3/4`.
/ 解码见证的平均速率：`(1/2)(1) + (1/2)(1/2) = 3/4`。 -/
lemma witness_meanRate :
    AIEHET.meanRate (bridgeModel FLTMOM.twoComponentExample) = 3 / 4 := by
  rw [meanRate_bridgeModel]
  simp [FLTMOM.twoComponentExample, FLTMOM.twoComponent,
    FLTMOM.MultiexponentialDecay.totalAmplitude]
  norm_num

/-- The decoded witness second moment: `(1/2)(1)^2 + (1/2)(1/2)^2 = 5/8`.
/ 解码见证的二阶矩：`(1/2)(1)^2 + (1/2)(1/2)^2 = 5/8`。 -/
lemma witness_secondMoment :
    AIEHET.secondMoment (bridgeModel FLTMOM.twoComponentExample) = 5 / 8 := by
  rw [secondMoment_bridgeModel]
  simp [FLTMOM.twoComponentExample, FLTMOM.twoComponent,
    FLTMOM.MultiexponentialDecay.totalAmplitude]
  norm_num

/-- The decoded witness curvature invariant equals the rate variance
`5/8 - (3/4)^2 = 1/16 > 0`.
/ 解码见证的曲率不变量等于速率方差 `5/8 - (3/4)^2 = 1/16 > 0`。 -/
lemma witness_curvature :
    AIEHET.curvatureInvariant (bridgeModel FLTMOM.twoComponentExample) = 1 / 16 := by
  rw [AIEHET.curvatureInvariant_eq_weightedVariance,
    AIEHET.weightedVariance_eq, witness_secondMoment, witness_meanRate]
  norm_num

/-- The witness satisfies the strict curvature criterion.  /
见证满足严格曲率判据。 -/
lemma witness_curvature_pos :
    0 < AIEHET.curvatureInvariant (bridgeModel FLTMOM.twoComponentExample) := by
  rw [witness_curvature]
  norm_num

/-- Numerical strictness of the lifetime ordering at the witness:
`τ_A = 3/2 < 5/3 = τ_I`.  / 见证点处寿命次序的数值严格性：
`τ_A = 3/2 < 5/3 = τ_I`。 -/
lemma witness_tau_strict :
    FLTMOM.twoComponentExample.tauA < FLTMOM.twoComponentExample.tauI := by
  rw [FLTMOM.twoComponentExample_tauA, FLTMOM.twoComponentExample_tauI]
  norm_num

/-- The witness's equivalence instance: the left strict curvature criterion
and the right strict lifetime ordering agree at the concrete model.
/ 见证点的等价实例：在该具体模型上左侧严格曲率判据与右侧严格寿命次序一致。 -/
lemma witness_strict_iff :
    0 < AIEHET.curvatureInvariant (bridgeModel FLTMOM.twoComponentExample) ↔
      FLTMOM.twoComponentExample.tauA < FLTMOM.twoComponentExample.tauI :=
  curvature_pos_iff_tau_strict FLTMOM.twoComponentExample

/-- Boundary model with a zero-amplitude component: `a = (1, 0)`, `τ = (1, 2)`.
The second component has a different (finite positive) lifetime but zero
amplitude.  / 含零振幅组分的边界模型：`a=(1,0)`、`τ=(1,2)`。第二个组分具有
不同（有限正）寿命但振幅为零。 -/
def zeroAmpModel : FLTMOM.MultiexponentialDecay 2 :=
  FLTMOM.twoComponent 1 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The zero-amplitude boundary model has `UniformLifetime`: only the
positive-amplitude component matters.  / 零振幅边界模型满足 `UniformLifetime`：
只有正振幅组分起作用。 -/
lemma zeroAmpModel_uniform : zeroAmpModel.UniformLifetime := by
  unfold FLTMOM.MultiexponentialDecay.UniformLifetime
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp [zeroAmpModel, FLTMOM.twoComponent] at hi hj ⊢

/-- For the zero-amplitude model, `τ_I = τ_A`.  / 对零振幅模型有 `τ_I = τ_A`。 -/
lemma zeroAmpModel_tau_eq : zeroAmpModel.tauI = zeroAmpModel.tauA :=
  (FLTMOM.MultiexponentialDecay.tauI_eq_tauA_iff_uniform zeroAmpModel).mpr
    zeroAmpModel_uniform

/-- For the zero-amplitude model, the decoded left curvature invariant
vanishes, matching the right equality case.  / 对零振幅模型，解码后的左侧
曲率不变量为零，与右侧等号情形一致。 -/
lemma zeroAmpModel_curvature_zero :
    AIEHET.curvatureInvariant (bridgeModel zeroAmpModel) = 0 :=
  (curvature_eq_zero_iff_tau_eq zeroAmpModel).mpr zeroAmpModel_tau_eq

/-- Boundary lemma: the zero-amplitude component carries a distinct lifetime
(`τ 0 = 1 ≠ 2 = τ 1`), yet because its amplitude is `0` it does not enter the
support-normalized left model nor the right uniform-lifetime criterion.
/ 边界引理：零振幅组分具有不同寿命（`τ 0 = 1 ≠ 2 = τ 1`），但由于振幅为 `0`，
它既不进入支撑集归一化的左侧模型，也不进入右侧一致寿命判据。 -/
lemma boundary_zero_amplitude_component :
    zeroAmpModel.a 1 = 0 ∧
    zeroAmpModel.τ 0 ≠ zeroAmpModel.τ 1 ∧
    ¬ (∃ i j : Fin 2, 0 < zeroAmpModel.a i ∧ 0 < zeroAmpModel.a j ∧
        zeroAmpModel.τ i ≠ zeroAmpModel.τ j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zeroAmpModel, FLTMOM.twoComponent]
  · simp [zeroAmpModel, FLTMOM.twoComponent]
  · rintro ⟨i, j, hi, hj, hne⟩
    fin_cases i <;> fin_cases j <;>
      simp [zeroAmpModel, FLTMOM.twoComponent] at hi hj hne

/-- Boundary lemma: left models allowing a zero decay rate lie outside the
image of the decoder.  Every decoded model has strictly positive rates (since
right lifetimes satisfy `τ_i > 0`), whereas the left interface's concrete
heterogeneous witness `AIEHET.witnessHeterogeneous` has a zero rate.

/ 边界引理：允许零衰减率的左侧模型位于解码映射的像之外。每个解码模型都有
严格正速率（因右侧寿命 `τ_i > 0`），而左接口的具体异质见证
`AIEHET.witnessHeterogeneous` 含零速率。 -/
lemma boundary_left_zero_rate :
    (∃ i : Fin 2, (AIEHET.witnessHeterogeneous).rate i = 0) ∧
    (∀ {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) (i : PosSupport M),
      0 < (bridgeModel M).rate i) := by
  refine ⟨?_, ?_⟩
  · exact ⟨0, by simp [AIEHET.witnessHeterogeneous]⟩
  · intro n M i
    exact bridgeModel_rate_pos M i

end Witness

end ChemRelation
