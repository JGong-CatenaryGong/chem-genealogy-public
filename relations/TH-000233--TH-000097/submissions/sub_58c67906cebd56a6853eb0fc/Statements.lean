/-
  Main declarations for the relation between TH-000233 (ordered two-exponential
  structural identifiability) and TH-000097 (multiexponential lifetime moments
  and ordering).

  [English] `ChemRelation.Result` composes the left identifiability result with
  the right moment-ordering theorem on their shared two-exponential model class.
  The boundary lemmas isolate the equality case (excluded on the left class but
  realised by the right single-component example) and the non-injectivity of the
  two right moment invariants on the left parameters (a common amplitude scaling
  leaves `τ_A`, `τ_I` unchanged while changing the trace).

  [中文] `ChemRelation.Result` 在共享的双指数模型类上组合左可识别性结果与右矩
  次序定理。边界引理分离出等号情形（在左模型类上被排除，但由右单组分例子实现）
  以及右的两个矩不变量在左参数上的非单射性（共同振幅缩放保持 `τ_A`、`τ_I` 不变
  而改变轨迹）。
-/
import Proofs

namespace ChemRelation

open DECAYID

noncomputable section

/-- **Main declaration.**  Under the bridge mapping `ChemRelation.toDecay`, for
every admissible ordered two-exponential representation `p`:

* the left ideal trace equals the right-hand intensity;
* the right-hand main theorem `FLTMOM.fltmom_main` holds at the image;
* the left ordered rates and positive amplitudes force strict right-hand moment
  ordering `τ_A < τ_I` and exclude the right-hand `UniformLifetime` equality
  branch;
* the mapped moments have the stated closed forms in the left parameters;
* two admissible left representations agreeing on the complete trace are equal,
  and their mapped `τ_A`, `τ_I` coincide.

  **主声明。** 在桥映射 `ChemRelation.toDecay` 下，对每个可容许有序双指数表示 `p`：

* 左理想轨迹等于右强度；
* 右工件主定理 `FLTMOM.fltmom_main` 在其像上成立；
* 左有序速率与正振幅迫使右矩严格有序 `τ_A < τ_I`，并排除右的 `UniformLifetime`
  等号分支；
* 映射矩具有所给左参数闭式；
* 在完整轨迹上相同的两个可容许左表示相等，且它们映射后的 `τ_A`、`τ_I` 相同。 -/
theorem Result (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    (∀ t : ℝ, (toDecay p hp).intensity t = DECAYID.trace p t) ∧
    FLTMOM.LifetimeMomentsStatement (toDecay p hp) ∧
    ((toDecay p hp).tauA < (toDecay p hp).tauI ∧
      ¬ (toDecay p hp).UniformLifetime) ∧
    (mapTauA p hp = (p.af * (1 / p.lf) + p.as * (1 / p.ls)) / (p.af + p.as)) ∧
    (mapTauI p hp =
      (p.af * (1 / p.lf) ^ 2 + p.as * (1 / p.ls) ^ 2) /
        (p.af * (1 / p.lf) + p.as * (1 / p.ls))) ∧
    (∀ (q : DECAYID.TwoExp), ∀ hq : DECAYID.Admissible q,
      traceAgreement p q →
        p = q ∧ mapTauA q hq = mapTauA p hp ∧ mapTauI q hq = mapTauI p hp) :=
  result p hp

/-- **Equality boundary.**  On every admissible left parameter the right-hand
moment ordering is strict and the `UniformLifetime` equality branch is excluded.

  **等号边界。** 在每个可容许左参数上，右工件的矩次序是严格的，且
  `UniformLifetime` 等号分支被排除。 -/
theorem equality_case_excluded (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    (toDecay p hp).tauA < (toDecay p hp).tauI ∧
      ¬ (toDecay p hp).UniformLifetime :=
  ⟨toDecay_strict p hp, toDecay_not_uniform p hp⟩

/-- **Regime boundary.**  The right-hand equality case is nonempty in the
right model class (the single-component example has `τ_I = τ_A`), but it is
disjoint from the left image class, where both amplitudes are positive and the
two lifetimes are distinct.

  **区域边界。** 右工件的等号情形在右模型类中非空（单组分例子满足
  `τ_I = τ_A`），但它与左像模型类不交；左像类中两个振幅为正且寿命互异。 -/
theorem equality_boundary :
    FLTMOM.singleComponentExample.tauI = FLTMOM.singleComponentExample.tauA ∧
    (∀ (p : DECAYID.TwoExp), ∀ hp : DECAYID.Admissible p,
      (toDecay p hp).tauI ≠ (toDecay p hp).tauA ∧
        ¬ (toDecay p hp).UniformLifetime) := by
  refine ⟨FLTMOM.singleComponentExample_eq, ?_⟩
  intro p hp
  exact ⟨ne_of_gt (toDecay_strict p hp), toDecay_not_uniform p hp⟩

namespace Witness

/-- A concrete admissible left representation: `(a_f, a_s, λ_f, λ_s) =
(1, 1, 1, 1/2)`.  Its image under the bridge is the right two-component model
with amplitudes `(1, 1)` and lifetimes `(1, 2)`.

  一个具体可容许左表示：`(a_f, a_s, λ_f, λ_s) = (1, 1, 1, 1/2)`。其桥像为右
  二组分模型，振幅 `(1, 1)`、寿命 `(1, 2)`。 -/
def pUnit : DECAYID.TwoExp := { af := 1, as := 1, lf := 1, ls := 1 / 2 }

theorem pUnit_admissible : DECAYID.Admissible pUnit := by
  norm_num [DECAYID.Admissible, pUnit]

theorem pUnit_mapTauA : mapTauA pUnit pUnit_admissible = 3 / 2 := by
  rw [mapTauA_eq]
  norm_num [pUnit]

theorem pUnit_mapTauI : mapTauI pUnit pUnit_admissible = 5 / 3 := by
  rw [mapTauI_eq]
  norm_num [pUnit]

theorem pUnit_trace_zero : DECAYID.trace pUnit 0 = 2 := by
  norm_num [DECAYID.trace, pUnit]

theorem pUnit_intensity_zero :
    (toDecay pUnit pUnit_admissible).intensity 0 = 2 := by
  rw [toDecay_intensity_point]
  exact pUnit_trace_zero

theorem pUnit_strict :
    (toDecay pUnit pUnit_admissible).tauA <
      (toDecay pUnit pUnit_admissible).tauI :=
  toDecay_strict pUnit pUnit_admissible

/-- **Non-empty concrete witness.**  At `pUnit = (1, 1, 1, 1/2)` the mapped
right moments are the concrete numbers `τ_A = 3/2` and `τ_I = 5/3`, the moment
ordering is strict, the trace is `I(0) = 2`, and the trace bridge holds at every
time.

  **非空具体见证。** 在 `pUnit = (1, 1, 1, 1/2)` 处，映射后的右矩为具体数值
  `τ_A = 3/2`、`τ_I = 5/3`，矩次序严格，轨迹满足 `I(0) = 2`，且轨迹桥在每一
  时刻成立。 -/
theorem witness_values :
    DECAYID.Admissible pUnit ∧
    (toDecay pUnit pUnit_admissible).tauA = 3 / 2 ∧
    (toDecay pUnit pUnit_admissible).tauI = 5 / 3 ∧
    (toDecay pUnit pUnit_admissible).tauA < (toDecay pUnit pUnit_admissible).tauI ∧
    (∀ t : ℝ, (toDecay pUnit pUnit_admissible).intensity t = DECAYID.trace pUnit t) ∧
    DECAYID.trace pUnit 0 = 2 := by
  refine ⟨pUnit_admissible, ?_, ?_, pUnit_strict, ?_, pUnit_trace_zero⟩
  · simpa [mapTauA] using pUnit_mapTauA
  · simpa [mapTauI] using pUnit_mapTauI
  · exact toDecay_intensity_point pUnit pUnit_admissible

/-- The main declaration instantiated at the concrete witness `pUnit`: the
mapped moments are explicitly `3/2` and `5/3`, their ordering is strict, and the
trace bridge holds at every time.

  主声明在具体见证 `pUnit` 上的实例：映射矩显式为 `3/2` 与 `5/3`，次序严格，且
  轨迹桥在每一时刻成立。 -/
theorem witness_Result :
    (toDecay pUnit pUnit_admissible).tauA = 3 / 2 ∧
    (toDecay pUnit pUnit_admissible).tauI = 5 / 3 ∧
    (toDecay pUnit pUnit_admissible).tauA < (toDecay pUnit pUnit_admissible).tauI ∧
    (∀ t : ℝ, (toDecay pUnit pUnit_admissible).intensity t = DECAYID.trace pUnit t) := by
  have h := result pUnit pUnit_admissible
  refine ⟨?_, ?_, h.2.2.1.1, h.1⟩
  · simpa [mapTauA] using pUnit_mapTauA
  · simpa [mapTauI] using pUnit_mapTauI

/-- A second admissible parameter tuple, obtained from `pUnit` by doubling both
amplitudes.  It has a different trace but the same mapped moment invariants.

  第二个可容许参数组，由 `pUnit` 的两个振幅同时加倍得到。它的轨迹不同，但映射后
  的矩不变量相同。 -/
def pScaled : DECAYID.TwoExp := { af := 2, as := 2, lf := 1, ls := 1 / 2 }

theorem pScaled_admissible : DECAYID.Admissible pScaled := by
  norm_num [DECAYID.Admissible, pScaled]

theorem pUnit_ne_pScaled : pUnit ≠ pScaled := by
  intro h
  have hf : pUnit.af = pScaled.af := congrArg (fun p : DECAYID.TwoExp => p.af) h
  norm_num [pUnit, pScaled] at hf

theorem pScaled_mapTauA :
    mapTauA pScaled pScaled_admissible = mapTauA pUnit pUnit_admissible := by
  rw [mapTauA_eq pScaled pScaled_admissible, mapTauA_eq pUnit pUnit_admissible]
  norm_num [pScaled, pUnit]

theorem pScaled_mapTauI :
    mapTauI pScaled pScaled_admissible = mapTauI pUnit pUnit_admissible := by
  rw [mapTauI_eq pScaled pScaled_admissible, mapTauI_eq pUnit pUnit_admissible]
  norm_num [pScaled, pUnit]

/-- **Observational boundary.**  The right-hand pair `(τ_A, τ_I)` is not
injective on the left parameter class: `pUnit` and `pScaled` are distinct
admissible left parameters with the same mapped `τ_A` and `τ_I`, while their
traces differ already at `t = 0`.  The left identifiability theorem therefore
uses strictly more information than the two right-hand moments.

  **观测边界。** 右工件的对 `(τ_A, τ_I)` 在左参数类上不是单射：`pUnit` 与
  `pScaled` 是不同的可容许左参数，映射后的 `τ_A`、`τ_I` 相同，而轨迹在
  `t = 0` 处已经不同。因此左可识别性定理使用的信息严格多于右工件的两个矩。 -/
theorem moments_not_injective :
    pUnit ≠ pScaled ∧
    DECAYID.Admissible pUnit ∧ DECAYID.Admissible pScaled ∧
    mapTauA pScaled pScaled_admissible = mapTauA pUnit pUnit_admissible ∧
    mapTauI pScaled pScaled_admissible = mapTauI pUnit pUnit_admissible ∧
    DECAYID.trace pScaled 0 ≠ DECAYID.trace pUnit 0 := by
  refine ⟨pUnit_ne_pScaled, pUnit_admissible, pScaled_admissible,
    pScaled_mapTauA, pScaled_mapTauI, ?_⟩
  norm_num [DECAYID.trace, pScaled, pUnit]

end Witness

end

end ChemRelation
