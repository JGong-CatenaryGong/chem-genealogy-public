/-
  OBSS — definitions for the optical Bloch steady-state saturation theory
  (TH-000092).

  Model / 模型:
  A two-level emitter driven near resonance in the rotating-wave
  approximation, with population decay rate `Γ`, Rabi frequency `Ω`, and
  detuning `Δ`.  This artifact formalizes the *standard radiative Bloch
  convention*: the excited population is `rhoEE`, the rotating-frame
  coherence is `u + i v`, the coherence lifetime is `2 / Γ` (coherence decay
  rate `Γ/2`), there is no pure dephasing and no incoherent pumping, and the
  ground-state population is `1 - rhoEE` (unit trace).

  `IsSteadyState` is the algebraic condition that the three real optical
  Bloch equations vanish:
  * population:  `0 = -Γ rhoEE - Ω v`;
  * coherence real part: `0 = -(Γ/2) u - Δ v`;
  * coherence imaginary part: `0 = Δ u - (Γ/2) v + (Ω/2)(2 rhoEE - 1)`.
  The signs follow the convention in which the drive term in the population
  equation is `-Ω v`; this is the convention that reproduces the card's
  formula `rhoEE = Ω² / (Γ² + 4Δ² + 2Ω²)`.

  `excitedPopulation` is the card's closed-form steady-state population.
  `resonantPopulation` is its resonant value `Ω²/(Γ² + 2Ω²)`, and
  `resonantPopulationSq` is the same function written in the variable
  `x = Ω²`, which is the variable in which the card states monotonicity and
  the limit.  `saturationParameter` is the standard radiative saturation
  parameter `s = 2Ω²/Γ²`.  `halfWidthHalfMaximum` is the detuning half-width
  at half maximum, `√(Γ² + 2Ω²)/2`.  `explicitState` is the explicit
  steady-state coherence used to exhibit a solution for nonzero drive.

  本工件形式化标准辐射 Bloch 约定：激发态布居为 `rhoEE`，旋转坐标系下
  的相干量为 `u + i v`，相干寿命为 `2/Γ`（相干衰减率 `Γ/2`），无纯退相、
  无不相干泵浦，基态布居为 `1 - rhoEE`（迹为一）。`IsSteadyState` 是三个
  实光学 Bloch 方程右端为零的代数条件。`excitedPopulation` 是卡片给出的
  稳态布居闭式；`resonantPopulation` 是共振值 `Ω²/(Γ² + 2Ω²)`；
  `resonantPopulationSq` 把它写成变量 `x = Ω²` 的函数，便于直接表达卡片
  关于 `Ω²` 的单调性与极限；`saturationParameter` 是标准辐射饱和参数
  `s = 2Ω²/Γ²`；`halfWidthHalfMaximum` 是失谐半高半宽
  `√(Γ² + 2Ω²)/2`；`explicitState` 是用于展示非零驱动下显式稳态相干量的
  构造。
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

noncomputable section

namespace OBSS

/-- A real two-level optical Bloch state in the rotating frame: excited-state
population `rhoEE`, and the real and imaginary parts `coherenceRe`,
`coherenceIm` of the rotating-frame coherence.

旋转坐标系中的实二能级光学 Bloch 态：激发态布居 `rhoEE`，以及旋转坐标系
相干量的实部 `coherenceRe` 与虚部 `coherenceIm`。 -/
structure BlochState where
  rhoEE : ℝ
  coherenceRe : ℝ
  coherenceIm : ℝ

/-- The steady-state optical Bloch equations in the standard radiative
convention: population decay `Γ`, coherence decay `Γ/2`, Rabi coupling `Ω/2`,
detuning `Δ`, unit trace, no pure dephasing and no incoherent pumping.

标准辐射约定下的稳态光学 Bloch 方程：布居衰减 `Γ`、相干衰减 `Γ/2`、
Rabi 耦合 `Ω/2`、失谐 `Δ`、迹为一、无纯退相、无不相干泵浦。 -/
def IsSteadyState (Γ Ω Δ : ℝ) (s : BlochState) : Prop :=
  Γ * s.rhoEE + Ω * s.coherenceIm = 0 ∧
  (Γ / 2) * s.coherenceRe + Δ * s.coherenceIm = 0 ∧
  Δ * s.coherenceRe - (Γ / 2) * s.coherenceIm
    + Ω * s.rhoEE - Ω / 2 = 0

/-- The card's closed-form steady-state excited population
`ρ_ee = Ω² / (Γ² + 4Δ² + 2Ω²)`.

卡片给出的稳态激发态布居闭式
`ρ_ee = Ω² / (Γ² + 4Δ² + 2Ω²)`。 -/
noncomputable def excitedPopulation (Γ Ω Δ : ℝ) : ℝ :=
  Ω ^ 2 / (Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2)

/-- The resonant excited population `Ω² / (Γ² + 2Ω²)`.

共振激发态布居 `Ω² / (Γ² + 2Ω²)`。 -/
noncomputable def resonantPopulation (Γ Ω : ℝ) : ℝ :=
  Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)

/-- The resonant population as a function of the squared Rabi frequency
`x = Ω²`: `x / (Γ² + 2x)`.

把共振布居写成平方 Rabi 频率 `x = Ω²` 的函数：`x / (Γ² + 2x)`。 -/
noncomputable def resonantPopulationSq (Γ x : ℝ) : ℝ :=
  x / (Γ ^ 2 + 2 * x)

/-- The standard radiative saturation parameter `s = 2Ω²/Γ²`.

标准辐射饱和参数 `s = 2Ω²/Γ²`。 -/
noncomputable def saturationParameter (Γ Ω : ℝ) : ℝ :=
  2 * Ω ^ 2 / Γ ^ 2

/-- The detuning half-width at half maximum, `√(Γ² + 2Ω²)/2`.

失谐半高半宽 `√(Γ² + 2Ω²)/2`。 -/
noncomputable def halfWidthHalfMaximum (Γ Ω : ℝ) : ℝ :=
  Real.sqrt (Γ ^ 2 + 2 * Ω ^ 2) / 2

/-- An explicit steady-state coherence for nonzero drive:
`rhoEE = excitedPopulation Γ Ω Δ`,
`u = 2 Δ rhoEE / Ω`, `v = -Γ rhoEE / Ω`.

非零驱动下的显式稳态相干量：
`rhoEE = excitedPopulation Γ Ω Δ`，
`u = 2 Δ rhoEE / Ω`，`v = -Γ rhoEE / Ω`。 -/
noncomputable def explicitState (Γ Ω Δ : ℝ) : BlochState where
  rhoEE := excitedPopulation Γ Ω Δ
  coherenceRe := 2 * Δ * excitedPopulation Γ Ω Δ / Ω
  coherenceIm := - Γ * excitedPopulation Γ Ω Δ / Ω

end OBSS
