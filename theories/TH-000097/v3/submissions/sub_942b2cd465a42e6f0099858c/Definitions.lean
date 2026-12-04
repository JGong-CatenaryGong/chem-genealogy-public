import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Definitions module / 定义模块.

  【中文】本模块给出理论卡涉及的对象与关系：
  * `MultiexponentialDecay` — 有限非负多指数衰减模型
    $I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$，其中 $a_i\ge0$、$\tau_i>0$ 且 $A=\sum_ia_i>0$；
  * `MultiexponentialDecay.intensity` — 衰减强度 $I(t)$；
  * `MultiexponentialDecay.totalAmplitude` / `firstMoment` / `secondMoment` —
    $A=\sum_ia_i$、$\sum_ia_i\tau_i$、$\sum_ia_i\tau_i^2$；
  * `MultiexponentialDecay.tauA` — 振幅加权平均寿命 $\tau_A=A^{-1}\sum_ia_i\tau_i$；
  * `MultiexponentialDecay.tauI` — 积分强度加权平均寿命
    $\tau_I=\int_0^\infty tI(t)\,dt\big/\int_0^\infty I(t)\,dt$（按卡片以积分之比定义）；
  * `MultiexponentialDecay.weightVariance` — 以 $a_i/A$ 为权重的寿命方差
    $\sum_i(a_i/A)(\tau_i-\tau_A)^2$；
  * `MultiexponentialDecay.UniformLifetime` — 「所有 $a_i>0$ 的组分具有相同 $\tau_i$」；
  * `lifetimeDimension` / `decayRateDimension` 与 `tauAQuantity` / `tauIQuantity` /
    `tauAInSeconds` — kernel `Dimension` / `Quantity` / `SIUnit` 的单位与量纲接口。

  [English] This module introduces the objects and relations of the Theory Card:
  * `MultiexponentialDecay` — the finite nonnegative multiexponential decay model
    $I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$ with $a_i\ge0$, $\tau_i>0$ and $A=\sum_ia_i>0$;
  * `MultiexponentialDecay.intensity` — the decay intensity $I(t)$;
  * `MultiexponentialDecay.totalAmplitude` / `firstMoment` / `secondMoment` —
    $A=\sum_ia_i$, $\sum_ia_i\tau_i$ and $\sum_ia_i\tau_i^2$;
  * `MultiexponentialDecay.tauA` — the amplitude-weighted mean lifetime
    $\tau_A=A^{-1}\sum_ia_i\tau_i$;
  * `MultiexponentialDecay.tauI` — the integrated-intensity-weighted mean lifetime
    $\tau_I=\int_0^\infty tI(t)\,dt\big/\int_0^\infty I(t)\,dt$ (defined as the ratio of the two
    integrals, exactly as in the card);
  * `MultiexponentialDecay.weightVariance` — the variance of the lifetimes under the weights
    $a_i/A$, i.e. $\sum_i(a_i/A)(\tau_i-\tau_A)^2$;
  * `MultiexponentialDecay.UniformLifetime` — "every component with $a_i>0$ has the same
    $\tau_i$";
  * `lifetimeDimension` / `decayRateDimension` and `tauAQuantity` / `tauIQuantity` /
    `tauAInSeconds` — the unit and dimension interface to the kernel `Dimension` / `Quantity` /
    `SIUnit`.

  Kernel reuse / kernel 复用：`Dimension`、`Quantity`、`SIUnit`（`SIUnit.second`）来自
  `ChemLean.Kernel.Units`（其本身重新导出 `ChemLean.Kernel.Dimensions`），本工件不重写这些概念。
  分析性陈述直接作用在 `ℝ` 上（与 kernel `Quantity` 的 `.val` 投影一致），单位与参考态约定记录在
  manifest 的 `units_conventions` 中。卡片模型不含背景项与仪器卷积，因此本工件也不引入相应参数。
-/

namespace FLTMOM

open ChemLean.Kernel Real MeasureTheory Set

/-- The finite nonnegative multiexponential decay model of the Theory Card:
    `I(t) = ∑ i, a i * exp (-t / τ i)` with `a i ≥ 0`, `τ i > 0` and `A = ∑ i, a i > 0`.
    / 理论卡的有限非负多指数衰减模型：$I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$，
    其中 $a_i\ge0$、$\tau_i>0$ 且 $A=\sum_ia_i>0$。

    * `a` — the amplitudes $a_i$ (nonnegative);
    * `τ` — the component lifetimes $\tau_i$ (positive);
    * `ha` — $a_i\ge0$ for every component;
    * `hτ` — $\tau_i>0$ for every component;
    * `hA` — $A=\sum_ia_i>0$, so at least one component contributes. -/
structure MultiexponentialDecay (n : ℕ) where
  a : Fin n → ℝ
  τ : Fin n → ℝ
  ha : ∀ i, 0 ≤ a i
  hτ : ∀ i, 0 < τ i
  hA : 0 < ∑ i, a i

namespace MultiexponentialDecay

variable {n : ℕ}

/-- The decay intensity `I(t) = ∑ i, a i * exp (-t / τ i)`.
    / 衰减强度 $I(t)=\sum_i a_i e^{-t/\tau_i}$。 -/
noncomputable def intensity (M : MultiexponentialDecay n) (t : ℝ) : ℝ :=
  ∑ i, M.a i * Real.exp (-(t / M.τ i))

/-- The total amplitude `A = ∑ i, a i`. / 总振幅 $A=\sum_ia_i$。 -/
noncomputable def totalAmplitude (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i

/-- The first lifetime moment `∑ i, a i * τ i`, i.e. `∫₀^∞ I(t) dt`.
    / 一阶寿命矩 $\sum_i a_i\tau_i$，即 $\int_0^\infty I(t)\,dt$。 -/
noncomputable def firstMoment (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i * M.τ i

/-- The second lifetime moment `∑ i, a i * τ i ^ 2`, i.e. `∫₀^∞ t I(t) dt`.
    / 二阶寿命矩 $\sum_i a_i\tau_i^2$，即 $\int_0^\infty tI(t)\,dt$。 -/
noncomputable def secondMoment (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i * (M.τ i) ^ 2

/-- The amplitude-weighted mean lifetime `τ_A = A⁻¹ ∑ i, a i * τ i`.
    / 振幅加权平均寿命 $\tau_A=A^{-1}\sum_ia_i\tau_i$。 -/
noncomputable def tauA (M : MultiexponentialDecay n) : ℝ := M.firstMoment / M.totalAmplitude

/-- The integrated-intensity-weighted mean lifetime
    `τ_I = ∫₀^∞ t I(t) dt / ∫₀^∞ I(t) dt`, defined as the ratio of the two improper integrals.
    / 积分强度加权平均寿命 $\tau_I=\int_0^\infty tI(t)\,dt\big/\int_0^\infty I(t)\,dt$，
    按卡片以两个反常积分之比定义。 -/
noncomputable def tauI (M : MultiexponentialDecay n) : ℝ :=
  (∫ t : ℝ in Ioi 0, t * M.intensity t) / (∫ t : ℝ in Ioi 0, M.intensity t)

/-- The variance of the lifetimes under the weights `a i / A`:
    `∑ i, (a i / A) * (τ i - τ_A) ^ 2`.
    / 以 $a_i/A$ 为权重的寿命方差 $\sum_i(a_i/A)(\tau_i-\tau_A)^2$。 -/
noncomputable def weightVariance (M : MultiexponentialDecay n) : ℝ :=
  ∑ i, (M.a i / M.totalAmplitude) * (M.τ i - M.tauA) ^ 2

/-- Every component with `a i > 0` has the same lifetime: `∀ i j, a i > 0 → a j > 0 → τ i = τ j`.
    / 所有 $a_i>0$ 的组分具有相同的 $\tau_i$：$\forall i\,j,\ a_i>0\to a_j>0\to\tau_i=\tau_j$。 -/
def UniformLifetime (M : MultiexponentialDecay n) : Prop :=
  ∀ i j, M.a i > 0 → M.a j > 0 → M.τ i = M.τ j

end MultiexponentialDecay

/-- SI dimension of a component lifetime (and of both mean lifetimes): time.
    / 组分寿命（以及两种平均寿命）的 SI 量纲：时间。 -/
def lifetimeDimension : Dimension := Dimension.time

/-- SI dimension of the decay rate `1 / τ_i`: inverse time.
    / 衰减速率 $1/\tau_i$ 的 SI 量纲：时间的倒数。 -/
def decayRateDimension : Dimension := -Dimension.time

/-- The decay rate has the kernel dimension of a frequency, `Dimension.frequency`.
    / 衰减速率的量纲等于 kernel 的频率量纲 `Dimension.frequency`。 -/
theorem decayRateDimension_eq_frequency : decayRateDimension = Dimension.frequency := by
  decide

/-- A lifetime has the kernel dimension of time, `Dimension.time`.
    / 寿命的量纲等于 kernel 的时间量纲 `Dimension.time`。 -/
theorem lifetimeDimension_eq_time : lifetimeDimension = Dimension.time := rfl

namespace MultiexponentialDecay

variable {n : ℕ}

/-- The amplitude-weighted mean lifetime as a kernel `Quantity` of dimension time.
    / 振幅加权平均寿命，表示为量纲为时间的 kernel `Quantity`。 -/
noncomputable def tauAQuantity (M : MultiexponentialDecay n) : Quantity Dimension.time := ⟨M.tauA⟩

/-- The integrated-intensity-weighted mean lifetime as a kernel `Quantity` of dimension time.
    / 积分强度加权平均寿命，表示为量纲为时间的 kernel `Quantity`。 -/
noncomputable def tauIQuantity (M : MultiexponentialDecay n) : Quantity Dimension.time := ⟨M.tauI⟩

theorem tauAQuantity_val (M : MultiexponentialDecay n) : (tauAQuantity M).val = M.tauA := rfl

theorem tauIQuantity_val (M : MultiexponentialDecay n) : (tauIQuantity M).val = M.tauI := rfl

/-- The amplitude-weighted mean lifetime expressed numerically in the kernel unit `SIUnit.second`.
    / 用 kernel 单位 `SIUnit.second` 表示的振幅加权平均寿命数值。 -/
noncomputable def tauAInSeconds (M : MultiexponentialDecay n) : ℝ :=
  SIUnit.second.valueIn (tauAQuantity M)

theorem tauAInSeconds_eq (M : MultiexponentialDecay n) : tauAInSeconds M = M.tauA := by
  unfold tauAInSeconds SIUnit.valueIn
  rw [tauAQuantity_val]
  simp [SIUnit.second]

end MultiexponentialDecay

end FLTMOM
