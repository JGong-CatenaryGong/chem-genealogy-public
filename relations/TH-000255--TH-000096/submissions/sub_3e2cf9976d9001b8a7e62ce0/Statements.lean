/-
  Statements for the conditional-composition relation between TH-000255
  (AIEHET: finite heterogeneous local-decay model) and TH-000096 (PHASOR:
  fluorescence phasor universal semicircle).

  Main theorem `ChemRelation.Result`: for every finite heterogeneous left model
  on the positive-rate domain and every nonnegative modulation frequency, the
  left trace phasor is the right-hand intensity-fraction mixture of the
  component single-exponential phasors, lies in the right universal disk and
  its convex hull, satisfies the right semicircle theorem on the homogeneous
  subclass, is strictly inside the disk for heterogeneous rates with `ω > 0`,
  and is on the circle exactly in the homogeneous case when `ω > 0`.  The
  degenerate `ω = 0` boundary is recorded explicitly.

  本文件给出 TH-000255（AIEHET：有限异质局部衰减模型）与 TH-000096（PHASOR：荧光
  相量普适半圆）之间条件组合关系的主声明。主定理 `ChemRelation.Result`：对正速率
  域上的任意有限异质左模型与任意非负调制频率，左轨迹相量等于各分量单指数相量以
  强度分数权重构成的右工件质心，位于右工件普适圆盘及其凸包内；在齐次子类上满足
  右工件半圆定理；在 `ω > 0` 的异质子类上严格位于圆盘内部；当 `ω > 0` 时恰在
  圆周上当且仅当模型齐次。退化边界 `ω = 0` 亦显式记录。
-/
import Proofs

namespace ChemRelation

/-- **Left strict-variance criterion equals right strict interiority.**  For
    `ω > 0` the left card's strict curvature criterion
    `0 < I''(0) I(0) - (I'(0))²` (`AIEHET.curvature_strict_iff`) holds exactly
    when the trace phasor lies strictly inside the right universal disk.

    **左严格方差判据等于右严格内部性。** 当 `ω > 0` 时，左理论卡的严格曲率判据
    `0 < I''(0) I(0) - (I'(0))²`（`AIEHET.curvature_strict_iff`）成立当且仅当
    轨迹相量严格位于右工件普适圆盘内部。 -/
theorem curvature_strict_iff_inside_disk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ) (hω : 0 < ω) :
    (0 < AIEHET.initialCurvature M * AIEHET.emission M 0 -
        (AIEHET.initialSlope M) ^ 2) ↔
      InsideUniversalDisk (tracePhasor M ω) := by
  rw [AIEHET.curvature_strict_iff M]
  constructor
  · intro hhet
    exact inside_of_heterogeneous M hrate ω hω hhet
  · intro hinside
    by_contra h
    have hh : Homogeneous M := by
      intro i j
      by_contra hij
      exact h ⟨i, j, hij⟩
    have honc : OnUniversalCircle (tracePhasor M ω) :=
      (onCircle_iff_homogeneous M hrate ω hω).mpr hh
    unfold InsideUniversalDisk at hinside
    unfold OnUniversalCircle at honc
    linarith

/-- **Left zero-variance criterion equals right circle boundary.**  For
    `ω > 0` the left card's vanishing curvature criterion
    `I''(0) I(0) - (I'(0))² = 0` (`AIEHET.curvature_zero_iff`) holds exactly
    when the trace phasor lies on the right universal circle.

    **左零方差判据等于右圆周边界。** 当 `ω > 0` 时，左理论卡的零曲率判据
    `I''(0) I(0) - (I'(0))² = 0`（`AIEHET.curvature_zero_iff`）成立当且仅当
    轨迹相量位于右工件普适圆周上。 -/
theorem curvature_zero_iff_on_circle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ) (hω : 0 < ω) :
    (AIEHET.initialCurvature M * AIEHET.emission M 0 -
        (AIEHET.initialSlope M) ^ 2 = 0) ↔
      OnUniversalCircle (tracePhasor M ω) := by
  rw [AIEHET.curvature_zero_iff M]
  constructor
  · intro hh
    exact (onCircle_iff_homogeneous M hrate ω hω).mpr hh
  · intro hcirc
    exact (onCircle_iff_homogeneous M hrate ω hω).mp hcirc

/-- **Main declaration: conditional composition of the AIEHET curvature model
    with the PHASOR universal semicircle.**

Let `M : AIEHET.DecayModel ι` be a finite heterogeneous local-decay model
with positive weights `w i > 0`, `∑ i, w i = 1` and nonnegative rates
`rate i ≥ 0`.  Assume the bridge hypothesis that every rate is strictly
positive (`PositiveRates M`), and let `ω ≥ 0` be a modulation angular
frequency.  Write

* `τ i = lifetime M i = (rate i)⁻¹`,
* `α i = intensityFraction M i = w i * τ i / ∑ j, w j * τ j`,
* `P i = PHASOR.singlePhasor (τ i) ω`,
* `P(M,ω) = tracePhasor M ω`.

Then:

1. (`model identification`) `P(M,ω) = PHASOR.mixturePhasor α P`, i.e. the left
   trace phasor is exactly the right center of mass of the component phasors
   with intensity-fraction weights;
2. (`disk`) `P(M,ω) ∈ PHASOR.phasorDisk`, by the right theorem
   `PHASOR.mixture_of_single_exponentials_mem_disk`;
3. (`convex hull`) `P(M,ω) ∈ convexHull ℝ (Set.range P)`, by
   `PHASOR.mixture_of_single_exponentials_mem_convexHull`;
4. (`homogeneous case`) if all left rates coincide (`Homogeneous M`), then
   `P(M,ω)` satisfies the right main theorem's semicircle conclusions
   `OnUniversalSemicircle`, which includes
   `(g - 1/2)² + s² = 1/4`, `0 < g ≤ 1`, `s ≥ 0`;
5. (`strict interior`) if `0 < ω` and the left rates are heterogeneous
   (`Heterogeneous M`, the left strict-variance case), then
   `InsideUniversalDisk P(M,ω)`, i.e. `(g - 1/2)² + s² < 1/4`;
6. (`boundary criterion`) if `0 < ω`, then `OnUniversalCircle P(M,ω)` holds
   exactly when `Homogeneous M`; thus on the bridged domain the left
   zero-variance criterion and the right circle-boundary criterion coincide;
7. (`degenerate frequency`) `P(M,0) = mkPhasor 1 0`, so the strictness in (5)
   genuinely requires `0 < ω`;
8. (`left strict curvature criterion`) if `0 < ω`, then the left card's strict
   curvature criterion `0 < I''(0) I(0) - (I'(0))²`
   (`AIEHET.curvature_strict_iff`) holds exactly when `InsideUniversalDisk P(M,ω)`;
9. (`left zero-variance criterion`) if `0 < ω`, then the left card's vanishing
   curvature criterion `I''(0) I(0) - (I'(0))² = 0`
   (`AIEHET.curvature_zero_iff`) holds exactly when `OnUniversalCircle P(M,ω)`.

The conclusion is conditional on the positive-rate bridge and on `ω ≥ 0`; it
does not claim an unconditional implication, result equivalence or model
equivalence between the two accepted artifacts.

  **主声明：AIEHET 曲率模型与 PHASOR 普适半圆的条件组合。**

  设 `M : AIEHET.DecayModel ι` 为有限异质局部衰减模型，权重 `w i > 0`、
  `∑ i, w i = 1`、速率 `rate i ≥ 0`。假设桥前提：所有速率严格为正
  （`PositiveRates M`），并设 `ω ≥ 0` 为调制角频率。记

  * `τ i = lifetime M i = (rate i)⁻¹`，
  * `α i = intensityFraction M i = w i * τ i / ∑ j, w j * τ j`，
  * `P i = PHASOR.singlePhasor (τ i) ω`，
  * `P(M,ω) = tracePhasor M ω`。

  则：

  1. （模型识别）`P(M,ω) = PHASOR.mixturePhasor α P`，即左轨迹相量恰是右工件
     以强度分数权重构成的质心；
  2. （圆盘）由右定理 `PHASOR.mixture_of_single_exponentials_mem_disk`，
     `P(M,ω) ∈ PHASOR.phasorDisk`；
  3. （凸包）由 `PHASOR.mixture_of_single_exponentials_mem_convexHull`，
     `P(M,ω) ∈ convexHull ℝ (Set.range P)`；
  4. （齐次情形）若所有左速率相同（`Homogeneous M`），则 `P(M,ω)` 满足右主定理的
     半圆结论 `OnUniversalSemicircle`，包括 `(g - 1/2)² + s² = 1/4`、
     `0 < g ≤ 1`、`s ≥ 0`；
  5. （严格内部）若 `0 < ω` 且左速率异质（`Heterogeneous M`，即左严格方差情形），
     则 `InsideUniversalDisk P(M,ω)`，即 `(g - 1/2)² + s² < 1/4`；
  6. （边界判据）若 `0 < ω`，则 `OnUniversalCircle P(M,ω)` 当且仅当
     `Homogeneous M`；因此在桥接域上左工件的零方差判据与右工件的圆周边界判据
     一致；
  7. （退化频率）`P(M,0) = mkPhasor 1 0`，故 (5) 的严格性确实需要 `0 < ω`；
  8. （左严格曲率判据）若 `0 < ω`，则左理论卡的严格曲率判据
     `0 < I''(0) I(0) - (I'(0))²`（`AIEHET.curvature_strict_iff`）成立当且仅当
     `InsideUniversalDisk P(M,ω)`；
  9. （左零方差判据）若 `0 < ω`，则左理论卡的零方差判据
     `I''(0) I(0) - (I'(0))² = 0`（`AIEHET.curvature_zero_iff`）成立当且仅当
     `OnUniversalCircle P(M,ω)`。

  结论以正速率桥与 `ω ≥ 0` 为条件；不声称两个已接受工件之间存在无条件蕴含、
  结果等价或模型等价。 -/
theorem Result {ι : Type*} [Fintype ι] [DecidableEq ι] (M : AIEHET.DecayModel ι)
    (hrate : PositiveRates M) (ω : ℝ) (hω : 0 ≤ ω) :
    (tracePhasor M ω =
        PHASOR.mixturePhasor (intensityFraction M)
          (fun i => PHASOR.singlePhasor (lifetime M i) ω)) ∧
    tracePhasor M ω ∈ PHASOR.phasorDisk ∧
    tracePhasor M ω ∈
      convexHull ℝ (Set.range fun i => PHASOR.singlePhasor (lifetime M i) ω) ∧
    (Homogeneous M → OnUniversalSemicircle (tracePhasor M ω)) ∧
    (0 < ω → Heterogeneous M → InsideUniversalDisk (tracePhasor M ω)) ∧
    (0 < ω → (OnUniversalCircle (tracePhasor M ω) ↔ Homogeneous M)) ∧
    tracePhasor M 0 = PHASOR.mkPhasor 1 0 ∧
    (0 < ω → ((0 < AIEHET.initialCurvature M * AIEHET.emission M 0 -
        (AIEHET.initialSlope M) ^ 2) ↔ InsideUniversalDisk (tracePhasor M ω))) ∧
    (0 < ω → ((AIEHET.initialCurvature M * AIEHET.emission M 0 -
        (AIEHET.initialSlope M) ^ 2 = 0) ↔ OnUniversalCircle (tracePhasor M ω))) := by
  refine ⟨tracePhasor_eq_mixturePhasor M hrate ω, tracePhasor_mem_disk M hrate ω hω,
    tracePhasor_mem_convexHull M hrate ω, ?_, ?_, ?_, tracePhasor_zero M hrate, ?_, ?_⟩
  · intro hh
    exact onSemicircle_of_homogeneous M hrate ω hω hh
  · intro hωpos hhet
    exact inside_of_heterogeneous M hrate ω hωpos hhet
  · intro hωpos
    exact onCircle_iff_homogeneous M hrate ω hωpos
  · intro hωpos
    exact curvature_strict_iff_inside_disk M hrate ω hωpos
  · intro hωpos
    exact curvature_zero_iff_on_circle M hrate ω hωpos

/-- On the homogeneous subclass the trace phasor is literally the right
    measured phasor of the matching single exponential (`I0 = 1`), so the right
    main theorem applies verbatim.  This is the direct formula-level link that
    justifies the `I0 = 1` normalization inside `Result`.

    在齐次子类上轨迹相量就是匹配单指数（`I0 = 1`）的右工件测量相量，故右主定理
    逐字适用。这是支撑 `Result` 中 `I0 = 1` 归一化的直接公式级联系。 -/
theorem Result_homogeneous_measured {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : AIEHET.DecayModel ι) (hrate : PositiveRates M) (ω : ℝ)
    (hh : Homogeneous M) (i0 : ι) :
    tracePhasor M ω = PHASOR.measuredPhasor 1 (lifetime M i0) ω :=
  tracePhasor_eq_measured_of_homogeneous M hrate ω i0 hh

namespace Witness

open AIEHET

noncomputable section

/-- Concrete bridge-eligible heterogeneous witness: two environments of equal
    weight `1/2` with positive distinct rates `1` and `2`.  (The left
    artifact's own heterogeneous witness `AIEHET.witnessHeterogeneous` uses
    rates `0` and `2` and therefore lies *outside* the positive-rate bridge.)

    具体桥可行的异质见证：两个环境权重均为 `1/2`，速率分别为正的 `1` 与 `2`。
    （左工件自带的异质见证 `AIEHET.witnessHeterogeneous` 使用速率 `0` 与 `2`，
    因而位于正速率桥之外。） -/
def witnessPositiveHetero : AIEHET.DecayModel (Fin 2) where
  w := fun _ => 1 / 2
  w_pos := by intro i; norm_num
  w_sum := by rw [Fin.sum_univ_two]; norm_num
  rate := fun i => if i = 0 then 1 else 2
  rate_nonneg := by
    intro i
    fin_cases i <;> simp

/-- The witness lies on the positive-rate domain.

    该见证位于正速率域。 -/
lemma witnessPositiveHetero_positiveRates : PositiveRates witnessPositiveHetero := by
  intro i
  fin_cases i <;> simp [witnessPositiveHetero]

/-- The witness is heterogeneous (rates `1 ≠ 2`).

    该见证是异质的（速率 `1 ≠ 2`）。 -/
lemma witnessPositiveHetero_heterogeneous : Heterogeneous witnessPositiveHetero := by
  refine ⟨0, 1, ?_⟩
  simp [witnessPositiveHetero]

/-- The left curvature invariant of the bridge-eligible heterogeneous witness
    is `1/4 > 0`, so the left strict-variance criterion holds at this witness.

    桥可行的异质见证的左曲率不变量为 `1/4 > 0`，故左严格方差判据在该见证上成立。 -/
lemma witnessPositiveHetero_curvatureInvariant :
    AIEHET.curvatureInvariant witnessPositiveHetero = 1 / 4 := by
  rw [AIEHET.curvatureInvariant_eq_weightedVariance, AIEHET.weightedVariance_eq]
  unfold AIEHET.secondMoment AIEHET.meanRate
  simp [witnessPositiveHetero, Fin.sum_univ_two]
  norm_num

/-- The intensity-fraction weights of the witness are `(2/3, 1/3)`.

    该见证的强度分数权重为 `(2/3, 1/3)`。 -/
lemma witnessPositiveHetero_intensityFraction (i : Fin 2) :
    intensityFraction witnessPositiveHetero i =
      if i = 0 then (2 / 3 : ℝ) else 1 / 3 := by
  fin_cases i <;>
    simp [intensityFraction, witnessPositiveHetero, lifetime, Fin.sum_univ_two] <;>
    norm_num

/-- At `ω = 1` the witness trace phasor is `(3/5, 7/15)`, strictly inside the
    universal disk.

    在 `ω = 1` 时该见证轨迹相量为 `(3/5, 7/15)`，严格位于普适圆盘内。 -/
lemma tracePhasor_witnessPositiveHetero :
    tracePhasor witnessPositiveHetero 1 = PHASOR.mkPhasor (3 / 5) (7 / 15) := by
  rw [tracePhasor_eq_mixturePhasor witnessPositiveHetero
    witnessPositiveHetero_positiveRates 1]
  rw [show intensityFraction witnessPositiveHetero =
      fun i : Fin 2 => if i = 0 then (2 / 3 : ℝ) else 1 / 3 from
    funext witnessPositiveHetero_intensityFraction]
  unfold PHASOR.mixturePhasor PHASOR.singlePhasor PHASOR.singleG PHASOR.singleS
    PHASOR.mkPhasor
  simp [Finset.centerMass, Fin.sum_univ_two, lifetime, witnessPositiveHetero]
  ext j
  fin_cases j <;> simp <;> norm_num

/-- The left homogeneous witness lies on the positive-rate domain and is
    homogeneous. -/
lemma witnessHomogeneous_positiveRates : PositiveRates AIEHET.witnessHomogeneous := by
  intro i
  simp [AIEHET.witnessHomogeneous]

/-- The left homogeneous witness is homogeneous. -/
lemma witnessHomogeneous_homogeneous : Homogeneous AIEHET.witnessHomogeneous := by
  intro i j
  simp [AIEHET.witnessHomogeneous]

/-- At `ω = 1` the homogeneous witness trace phasor is `(9/10, 3/10)`, on the
    universal semicircle.

    在 `ω = 1` 时齐次见证轨迹相量为 `(9/10, 3/10)`，位于普适半圆上。 -/
lemma tracePhasor_witnessHomogeneous :
    tracePhasor AIEHET.witnessHomogeneous 1 = PHASOR.mkPhasor (9 / 10) (3 / 10) := by
  rw [tracePhasor_eq_single_of_homogeneous AIEHET.witnessHomogeneous
    witnessHomogeneous_positiveRates 1 () witnessHomogeneous_homogeneous]
  simp [PHASOR.singlePhasor, PHASOR.singleG, PHASOR.singleS, PHASOR.mkPhasor,
    lifetime, AIEHET.witnessHomogeneous]
  norm_num

/-- The left artifact's heterogeneous witness has rate `0` and therefore fails
    the positive-rate bridge: the bridge is a genuine restriction of the left
    model class, not a consequence of its axioms.

    左工件自带的异质见证具有速率 `0`，故不满足正速率桥：该桥是对左模型类的真实
    限制，而不是其公理的推论。 -/
lemma not_positiveRates_leftWitness : ¬ PositiveRates AIEHET.witnessHeterogeneous := by
  intro h
  have h0 := h 0
  simp [AIEHET.witnessHeterogeneous] at h0

/-- **Naive same-weight mapping fails.**  The right `mixturePhasor` built with
    the left *amplitude* weights `w = (1/2, 1/2)` is `(13/20, 9/20)`, whereas
    the actual trace phasor at `ω = 1` is `(3/5, 7/15)`.  Hence the correct
    symbol mapping must use the intensity-fraction weights `α`, not `w`.

    **朴素同权重映射失败。** 用左工件*振幅*权重 `w = (1/2, 1/2)` 构造的右
    `mixturePhasor` 为 `(13/20, 9/20)`，而 `ω = 1` 时实际轨迹相量为
    `(3/5, 7/15)`。因此正确的符号映射必须使用强度分数权重 `α` 而不是 `w`。 -/
lemma naive_weight_mismatch :
    PHASOR.mixturePhasor (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun i => PHASOR.singlePhasor (lifetime witnessPositiveHetero i) 1) =
      PHASOR.mkPhasor (13 / 20) (9 / 20) ∧
    tracePhasor witnessPositiveHetero 1 ≠
      PHASOR.mixturePhasor (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun i => PHASOR.singlePhasor (lifetime witnessPositiveHetero i) 1) := by
  have hnaive :
      PHASOR.mixturePhasor (fun _ : Fin 2 => (1 / 2 : ℝ))
          (fun i => PHASOR.singlePhasor (lifetime witnessPositiveHetero i) 1) =
        PHASOR.mkPhasor (13 / 20) (9 / 20) := by
    unfold PHASOR.mixturePhasor PHASOR.singlePhasor PHASOR.singleG PHASOR.singleS
      PHASOR.mkPhasor
    simp [Finset.centerMass, Fin.sum_univ_two, lifetime, witnessPositiveHetero]
    ext j
    fin_cases j <;> simp <;> norm_num
  refine ⟨hnaive, ?_⟩
  rw [tracePhasor_witnessPositiveHetero, hnaive]
  intro h
  have h1 := congrArg PHASOR.phasorG h
  simp [PHASOR.phasorG, PHASOR.mkPhasor] at h1
  norm_num at h1

/-- **Non-empty concrete witness.**  Instantiates the main relation and its
    boundary clauses on concrete models:

    * the bridge-eligible heterogeneous witness (`rate = 1, 2`, `w = 1/2, 1/2`)
      satisfies the bridge, is heterogeneous, and has trace phasor
      `(3/5, 7/15)` strictly inside the disk at `ω = 1`;
    * the left homogeneous witness (`rate = 3`) is homogeneous and has trace
      phasor `(9/10, 3/10)` on the universal semicircle;
    * the left artifact's own heterogeneous witness (`rate = 0, 2`) fails the
      positive-rate bridge, showing the bridge is non-vacuous and genuinely
      restricts the left model class;
    * at `ω = 0` the heterogeneous witness phasor is `(1, 0)` on the circle,
      showing that `0 < ω` is needed for the strict-interiority clause;
    * the naive same-amplitude-weight mixture differs from the actual trace
      phasor, showing that the symbol mapping `w ↦ α` is substantive.

    **非空具体见证。** 在主关系及其边界条款上实例化具体模型：桥可行异质见证
    （`rate = 1, 2`、`w = 1/2, 1/2`）满足桥前提、异质，且 `ω = 1` 时轨迹相量为
    `(3/5, 7/15)` 并严格位于圆盘内部；左齐次见证（`rate = 3`）齐次且 `ω = 1` 时
    轨迹相量为 `(9/10, 3/10)` 位于普适半圆上；左工件自带异质见证（`rate = 0, 2`）
    不满足正速率桥，说明桥非空泛且真实限制左模型类；`ω = 0` 时异质见证相量为圆周
    上的 `(1, 0)`，说明严格内部条款需要 `0 < ω`；朴素同振幅权重混合与实际轨迹相量
    不同，说明符号映射 `w ↦ α` 具有实质内容。 -/
theorem witness_Result :
    PositiveRates witnessPositiveHetero ∧
    Heterogeneous witnessPositiveHetero ∧
    tracePhasor witnessPositiveHetero 1 = PHASOR.mkPhasor (3 / 5) (7 / 15) ∧
    InsideUniversalDisk (tracePhasor witnessPositiveHetero 1) ∧
    Homogeneous AIEHET.witnessHomogeneous ∧
    tracePhasor AIEHET.witnessHomogeneous 1 = PHASOR.mkPhasor (9 / 10) (3 / 10) ∧
    OnUniversalSemicircle (tracePhasor AIEHET.witnessHomogeneous 1) ∧
    ¬ PositiveRates AIEHET.witnessHeterogeneous ∧
    tracePhasor witnessPositiveHetero 0 = PHASOR.mkPhasor 1 0 ∧
    PHASOR.mixturePhasor (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun i => PHASOR.singlePhasor (lifetime witnessPositiveHetero i) 1) =
      PHASOR.mkPhasor (13 / 20) (9 / 20) ∧
    0 < AIEHET.curvatureInvariant witnessPositiveHetero ∧
    AIEHET.curvatureInvariant AIEHET.witnessHomogeneous = 0 := by
  refine ⟨witnessPositiveHetero_positiveRates, witnessPositiveHetero_heterogeneous,
    tracePhasor_witnessPositiveHetero, ?_, witnessHomogeneous_homogeneous,
    tracePhasor_witnessHomogeneous, ?_, not_positiveRates_leftWitness,
    tracePhasor_zero witnessPositiveHetero witnessPositiveHetero_positiveRates, ?_, ?_, ?_⟩
  · rw [tracePhasor_witnessPositiveHetero]
    unfold InsideUniversalDisk
    simp [PHASOR.phasorG, PHASOR.phasorS, PHASOR.mkPhasor]
    norm_num
  · rw [tracePhasor_witnessHomogeneous]
    unfold OnUniversalSemicircle OnUniversalCircle
    simp [PHASOR.phasorG, PHASOR.phasorS, PHASOR.mkPhasor]
    norm_num
  · exact (naive_weight_mismatch).1
  · rw [witnessPositiveHetero_curvatureInvariant]
    norm_num
  · exact AIEHET.witness_homogeneous_curvature

end

end Witness

end ChemRelation
