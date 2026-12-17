/-
  Relation between TH-000255 (AIEHET: finite heterogeneous local-decay model)
  and TH-000096 (PHASOR: frequency-domain fluorescence phasor universal
  semicircle).

  The left artifact supplies a finite model of local decay environments,
    M : DecayModel ι,  w i > 0,  ∑ i, w i = 1,  rate i ≥ 0,
  with normalized emission trace `I(t) = ∑ i, w i * exp (-(rate i * t))`, and
  proves the time-domain curvature identity
    `I''(0) I(0) - (I'(0))² = Var_w(λ) ≥ 0`, strict iff at least two rates
  differ.

  The right artifact supplies the frequency-domain phasor of a single
  exponential `I(t) = I0 * exp (-t/τ)` with `τ > 0`, `I0 > 0`, `ω ≥ 0`:
    `g = ∫ I cos / ∫ I`,  `s = ∫ I sin / ∫ I`,
  its identity `(g - 1/2)² + s² = 1/4` on the universal semicircle, and the
  convexity theorem that a finite nonnegative normalized mixture of such
  phasors lies in the corresponding closed disk.

  This file records the explicit bridge data:
  * `lifetime M i = (rate i)⁻¹` maps a left local decay rate to a right
    single-exponential lifetime; this identification is only meaningful on the
    positive-rate domain `PositiveRates M`;
  * `traceNorm`, `traceCos`, `traceSin`, `tracePhasor` define the phasor of the
    left trace by the *same* normalized-moment formulas as the right artifact;
  * `intensityFraction M i = w i * τ i / ∑ j, w j * τ j` are the weights with
    which the right-hand center of mass reproduces the phasor of the left trace
    (amplitude weights `w i` are *not* the right convex-combination weights);
  * `Homogeneous` / `Heterogeneous` name the left zero-variance and strict-variance cases;
  * `OnUniversalCircle`, `OnUniversalSemicircle`, `InsideUniversalDisk` name
    the right-hand geometric predicates tested by the relation.

  关系：TH-000255（AIEHET：有限异质局部衰减模型）与 TH-000096（PHASOR：频率域
  荧光相量的普适半圆）。

  左工件给出有限局部衰减环境模型
    `M : DecayModel ι`，`w i > 0`，`∑ i, w i = 1`，`rate i ≥ 0`，
  归一化发射轨迹 `I(t) = ∑ i, w i * exp (-(rate i * t))`，并证明时域曲率恒等式
    `I''(0) I(0) - (I'(0))² = Var_w(λ) ≥ 0`，当且仅当至少两个速率不同时严格。

  右工件给出单指数衰减 `I(t) = I0 * exp (-t/τ)`（`τ > 0`、`I0 > 0`、`ω ≥ 0`）的
  频率域相量
    `g = ∫ I cos / ∫ I`，`s = ∫ I sin / ∫ I`，
  其普适半圆恒等式 `(g - 1/2)² + s² = 1/4`，以及有限非负归一化混合相量位于相应
  闭圆盘的凸性定理。

  本文件记录显式桥数据：
  * `lifetime M i = (rate i)⁻¹` 把左局部衰减率映射为右单指数寿命；该识别只在
    正速率域 `PositiveRates M` 上有意义；
  * `traceNorm`、`traceCos`、`traceSin`、`tracePhasor` 用与右工件完全相同的
    归一化矩公式定义左轨迹的相量；
  * `intensityFraction M i = w i * τ i / ∑ j, w j * τ j` 是使右工件质心重现
    左轨迹相量的权重（振幅权重 `w i` 并不是正确的凸组合权重）；
  * `Homogeneous` / `Heterogeneous` 命名左工件的零方差/严格方差情形；
  * `OnUniversalCircle`、`OnUniversalSemicircle`、`InsideUniversalDisk` 命名
    本关系检验的右工件几何谓词。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open AIEHET PHASOR

noncomputable section

/-- Lifetime parameter `τ i = (rate i)⁻¹` attached to a local decay rate.
    This is the symbol-mapping bridge from the left decay rates to the right
    single-exponential lifetimes; it is defined for every real rate but has the
    right-hand `τ > 0` meaning only on the positive-rate domain
    `PositiveRates M`.

    与局部衰减率 `rate i` 关联的寿命参数 `τ i = (rate i)⁻¹`。这是从左衰减率到
    右单指数寿命的符号映射桥；它对任意实速率都有定义，但只有在正速率域
    `PositiveRates M` 上才具有右工件的 `τ > 0` 含义。 -/
def lifetime {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) (i : ι) : ℝ :=
  (M.rate i)⁻¹

/-- Positive-rate domain: every local decay rate is strictly positive, so the
    left model lies inside the right-hand `τ > 0` single-exponential class.
    This is the main bridge hypothesis: the left card only assumes
    `rate i ≥ 0`, so zero rates are allowed there but excluded here.

    正速率域：每个局部衰减率严格为正，从而左模型落在右工件的 `τ > 0`
    单指数类中。这是主要桥前提：左理论卡只假设 `rate i ≥ 0`，允许零速率，而这里
    将其排除。 -/
def PositiveRates {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) : Prop :=
  ∀ i, 0 < M.rate i

/-- Homogeneous left model: all local decay rates coincide; this is the
    zero-variance case of `AIEHET.curvature_zero_iff` and the case in which the
    left trace is one single exponential.

    齐次左模型：所有局部衰减率相同；这是 `AIEHET.curvature_zero_iff` 的零方差
    情形，也是左轨迹退化为单一指数衰减的情形。 -/
def Homogeneous {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) : Prop :=
  ∀ i j, M.rate i = M.rate j

/-- Heterogeneous left model: two local decay rates differ; this is exactly the
    strict-variance case `∃ i j, rate i ≠ rate j` of `AIEHET.curvature_strict_iff`.

    异质左模型：存在两个不同的局部衰减率；这恰是
    `AIEHET.curvature_strict_iff` 的严格方差情形 `∃ i j, rate i ≠ rate j`。 -/
def Heterogeneous {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) : Prop :=
  ∃ i j, M.rate i ≠ M.rate j

/-- Total intensity area `T = ∫₀^∞ I(t) dt` of the left emission trace.

    左发射轨迹的总强度面积 `T = ∫₀^∞ I(t) dt`。 -/
def traceNorm {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, AIEHET.emission M t

/-- In-phase numerator `∫₀^∞ I(t) cos (ω t) dt` of the left emission trace.

    左发射轨迹的同相分子 `∫₀^∞ I(t) cos (ω t) dt`。 -/
def traceCos {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) (ω : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, AIEHET.emission M t * Real.cos (ω * t)

/-- Quadrature numerator `∫₀^∞ I(t) sin (ω t) dt` of the left emission trace.

    左发射轨迹的正交分子 `∫₀^∞ I(t) sin (ω t) dt`。 -/
def traceSin {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) (ω : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, AIEHET.emission M t * Real.sin (ω * t)

/-- Frequency-domain phasor of the left emission trace.  It is defined by the
    *same* normalized-moment formulas as the right artifact's
    `PHASOR.measuredPhasor`; the only difference is that the numerator and
    denominator are the trace integrals of the finite heterogeneous emission
    rather than of one single exponential.

    左发射轨迹的频率域相量。它用与右工件 `PHASOR.measuredPhasor` 完全相同的
    归一化矩公式定义；唯一区别是分子与分母取有限异质发射的轨迹积分而非单个
    单指数的积分。 -/
def tracePhasor {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι) (ω : ℝ) :
    PHASOR.Phasor :=
  PHASOR.mkPhasor (traceCos M ω / traceNorm M) (traceSin M ω / traceNorm M)

/-- Intensity-fraction weights `α i = w i * τ i / ∑ j, w j * τ j`.  These are
    the weights with which the right-hand center of mass reproduces the phasor
    of the left trace; they differ from the left amplitude weights `w i`
    whenever the lifetimes are not all equal.

    强度分数权重 `α i = w i * τ i / ∑ j, w j * τ j`。这是使右工件质心重现左轨迹
    相量的权重；当各寿命不全相等时，它们与左工件的振幅权重 `w i` 不同。 -/
def intensityFraction {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι)
    (i : ι) : ℝ :=
  M.w i * lifetime M i / ∑ j, M.w j * lifetime M j

/-- Points on the universal circle `(g - 1/2)² + s² = 1/4` (the full circle,
    without the upper-arc sign conditions).

    普适圆周 `(g - 1/2)² + s² = 1/4` 上的点（整圆，不含上半圆符号条件）。 -/
def OnUniversalCircle (p : PHASOR.Phasor) : Prop :=
  (PHASOR.phasorG p - 1 / 2) ^ 2 + (PHASOR.phasorS p) ^ 2 = 1 / 4

/-- The universal semicircle of the right artifact: the upper arc
    `(g - 1/2)² + s² = 1/4`, `0 < g ≤ 1`, `s ≥ 0`.

    右工件的普适半圆：上半弧
    `(g - 1/2)² + s² = 1/4`、`0 < g ≤ 1`、`s ≥ 0`。 -/
def OnUniversalSemicircle (p : PHASOR.Phasor) : Prop :=
  OnUniversalCircle p ∧ 0 < PHASOR.phasorG p ∧ PHASOR.phasorG p ≤ 1 ∧
    0 ≤ PHASOR.phasorS p

/-- Strict interior of the universal disk:
    `(g - 1/2)² + s² < 1/4`.

    普适圆盘的严格内部：`(g - 1/2)² + s² < 1/4`。 -/
def InsideUniversalDisk (p : PHASOR.Phasor) : Prop :=
  (PHASOR.phasorG p - 1 / 2) ^ 2 + (PHASOR.phasorS p) ^ 2 < 1 / 4

end

end ChemRelation
