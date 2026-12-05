/-
  Theory TH-000096 — Fluorescence Phasor Universal Semicircle
  Definitions module.

  The card considers a single-exponential fluorescence decay
  `I(t) = I₀ exp(-t/τ)` with `τ > 0`, a modulation angular frequency `ω`,
  and the frequency-domain phasor
    `g = ∫₀^∞ I(t) cos(ωt) dt / ∫₀^∞ I(t) dt`,
    `s = ∫₀^∞ I(t) sin(ωt) dt / ∫₀^∞ I(t) dt`.
  We formalize the two normalized moments as `cosInt` and `sinInt`, the
  normalizing integral as `normInt`, and the resulting point in `ℝ²` as a
  `Phasor`.  The universal semicircle is the closed disk centered at
  `(1/2, 0)` with radius `1/2`.

  The only kernel object used is `ChemLean.Kernel.QuantityConvention`, which
  records the dimensionless convention and the requirement that instrument
  response and background are removed before using the ideal phasor.

  理论卡 TH-000096 —— 荧光寿命相量的普适半圆，定义模块。

  理论卡考虑单指数荧光衰减 `I(t) = I₀ exp(-t/τ)`（`τ > 0`）、调制角频率 `ω`
  以及频率域相量
    `g = ∫₀^∞ I(t) cos(ωt) dt / ∫₀^∞ I(t) dt`，
    `s = ∫₀^∞ I(t) sin(ωt) dt / ∫₀^∞ I(t) dt`。
  本模块把两个归一化矩形式化为 `cosInt`、`sinInt`，把归一化积分形式化为
  `normInt`，把所得点形式化为 `ℝ²` 中的 `Phasor`。普适半圆取为以 `(1/2,0)`
  为圆心、半径为 `1/2` 的闭圆盘。

  共享 kernel 只复用 `ChemLean.Kernel.QuantityConvention`，用于记录无量纲约定
  以及“使用理想衰减结论前必须扣除仪器响应和背景”的约定。
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import ChemLean.Kernel.Units

open Real Set Filter
open scoped Topology

namespace PHASOR

/-- The phasor plane `ℝ²` with its Euclidean (`L²`) norm. -/
abbrev Phasor : Type := EuclideanSpace ℝ (Fin 2)

/-- Build a phasor from its real and imaginary frequency-domain components. -/
noncomputable def mkPhasor (g s : ℝ) : Phasor := !₂[g, s]

/-- The `g` (real, in-phase) component of a phasor. -/
noncomputable def phasorG (p : Phasor) : ℝ := p 0

/-- The `s` (imaginary, out-of-phase) component of a phasor. -/
noncomputable def phasorS (p : Phasor) : ℝ := p 1

/-- Center `(1/2, 0)` of the universal semicircle. -/
noncomputable def semicircleCenter : Phasor := mkPhasor (1 / 2) 0

/-- Closed disk of radius `1/2` centered at `(1/2, 0)`. -/
noncomputable def phasorDisk : Set Phasor := Metric.closedBall semicircleCenter (1 / 2)

/-- Complex frequency variable `α = -1/τ + iω` used for the Fourier–Laplace
    integral of the single exponential. -/
noncomputable def alpha (τ ω : ℝ) : ℂ := (-1 / (τ : ℂ)) + (ω : ℂ) * Complex.I

/-- The single-exponential fluorescence decay `I(t) = I₀ exp(-t/τ)`. -/
noncomputable def decay (I0 τ : ℝ) (t : ℝ) : ℝ := I0 * Real.exp (-t / τ)

/-- Normalizing integral `∫₀^∞ I(t) dt`. -/
noncomputable def normInt (I0 τ : ℝ) : ℝ := ∫ t : ℝ in Ioi 0, decay I0 τ t

/-- In-phase moment `∫₀^∞ I(t) cos(ωt) dt`. -/
noncomputable def cosInt (I0 τ ω : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, decay I0 τ t * Real.cos (ω * t)

/-- Out-of-phase moment `∫₀^∞ I(t) sin(ωt) dt`. -/
noncomputable def sinInt (I0 τ ω : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, decay I0 τ t * Real.sin (ω * t)

/-- Complex integrand whose real and imaginary parts are the two moments. -/
noncomputable def cf (I0 τ ω : ℝ) (t : ℝ) : ℂ :=
  (I0 : ℂ) * Complex.exp (alpha τ ω * (t : ℂ))

/-- The measured phasor `(g, s)` obtained from the two normalized moments. -/
noncomputable def measuredPhasor (I0 τ ω : ℝ) : Phasor :=
  mkPhasor (cosInt I0 τ ω / normInt I0 τ) (sinInt I0 τ ω / normInt I0 τ)

/-- The `g` component of the ideal single-exponential phasor, `1/(1+(ωτ)²)`. -/
noncomputable def singleG (τ ω : ℝ) : ℝ := 1 / (1 + (ω * τ) ^ 2)

/-- The `s` component of the ideal single-exponential phasor, `ωτ/(1+(ωτ)²)`. -/
noncomputable def singleS (τ ω : ℝ) : ℝ := (ω * τ) / (1 + (ω * τ) ^ 2)

/-- The ideal single-exponential phasor point. -/
noncomputable def singlePhasor (τ ω : ℝ) : Phasor := mkPhasor (singleG τ ω) (singleS τ ω)

/-- Finite nonnegative mixture (center of mass) of phasor points.  When the
    weights sum to one this is exactly the convex combination used by the card. -/
noncomputable def mixturePhasor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) : Phasor :=
  Finset.univ.centerMass w p

/-- Kernel convention for the dimensionless phasor, including the explicit
    requirement that instrument response and background are removed. -/
def fluorescenceConvention : ChemLean.Kernel.QuantityConvention := {
  symbol := "P = (g, s)"
  unit := "dimensionless"
  reference := "ideal single-exponential decay after instrument-response and background removal"
}

end PHASOR
