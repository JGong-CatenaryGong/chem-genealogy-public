/-
  Fick diffusion equation and the Gaussian mean-squared displacement
  (TH-000191).

  The card states: (i) Fick's first law `J = -D ∇φ` plus the source-free
  continuity equation `∂_t φ + ∇·J = 0` give Fick's second law
  `∂_t φ = D ∇²φ`; (ii) the free-space point-source solution
  `φ(x,t) = M (4πDt)^{-d/2} exp(-|x|²/(4Dt))` carries total amount `M` for
  every `t > 0`; (iii) interpreting `φ/M` as a position density gives
  `⟨|X_t|²⟩ = 2 d D t`.

  This file fixes the model used by the artifact.  The Gaussian propagator on
  `Fin d → ℝ` is the product of `d` centred Gaussian factors with variance
  `2 D t`, which is exactly the measure with density
  `(4πDt)^{-d/2} exp(-|x|²/(4Dt))` with respect to Lebesgue measure; the
  second moment is then `2 d D t` in closed form.

  Fick 扩散方程与 Gaussian 均方位移（TH-000191）。

  卡片陈述：(i) Fick 第一定律 `J = -D ∇φ` 加无源连续方程
  `∂_t φ + ∇·J = 0` 给出第二定律 `∂_t φ = D ∇²φ`；(ii) 自由空间点源解
  `φ(x,t) = M (4πDt)^{-d/2} exp(-|x|²/(4Dt))` 对每个 `t > 0` 携带总量 `M`；
  (iii) 把 `φ/M` 读作位置密度得 `⟨|X_t|²⟩ = 2 d D t`。

  本文件固定工件所用的模型：`Fin d → ℝ` 上的 Gaussian 传播子取 `d` 个
  方差为 `2 D t` 的中心 Gaussian 因子之积，这正是相对 Lebesgue 测度密度为
  `(4πDt)^{-d/2} exp(-|x|²/(4Dt))` 的测度；二阶矩因此有闭式 `2 d D t`。
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Dimensions
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

open MeasureTheory

namespace FICK

/-- Diffusivity convention: `D` in `m² s⁻¹`, positive.

    扩散率约定：`D` 以 `m² s⁻¹` 计，正值。 -/
def diffusivityConvention : ChemLean.Kernel.QuantityConvention :=
  ⟨"D", "m^2 s^-1", "constant isotropic diffusivity"⟩

/-- Mean-squared-displacement convention: `⟨|ΔX|²⟩` in `m²`.

    均方位移约定：`⟨|ΔX|²⟩` 以 `m²` 计。 -/
def meanSquaredDisplacementConvention : ChemLean.Kernel.QuantityConvention :=
  ⟨"⟨|ΔX|²⟩", "m^2", "second moment of the position density"⟩

/-- The free-space Gaussian propagator on `Fin d → ℝ`: the product of `d`
    centred Gaussian factors of variance `v`.  This is the measure whose
    density is `(4πv)^{-d/2} exp(-|x|²/(4v))`.

    `Fin d → ℝ` 上的自由空间 Gaussian 传播子：`d` 个方差 `v` 的中心 Gaussian
    因子之积，即密度为 `(4πv)^{-d/2} exp(-|x|²/(4v))` 的测度。 -/
def propagator (d : ℕ) (v : NNReal) : Measure (Fin d → ℝ) :=
  Measure.pi (fun (_ : Fin d) => ProbabilityTheory.gaussianReal 0 v : (Fin d) → Measure ℝ)

/-- The variance parameter `2 D t` attached to a diffusivity `D` at time `t`,
    as a nonnegative real (the card requires `t > 0`, where this is positive).

    扩散率 `D` 在时间 `t` 的方差参数 `2 D t`，取作非负实数（卡片要求
    `t > 0`，此时为正）。 -/
def fickVariance (D t : ℝ) : NNReal :=
  Real.toNNReal (2 * D * t)

/-- The Fick propagator: the Gaussian propagator with variance parameter
    `2 D t`.

    Fick 传播子：方差参数取 `2 D t` 的 Gaussian 传播子。 -/
def fickPropagator (d : ℕ) (D t : ℝ) : Measure (Fin d → ℝ) :=
  propagator d (fickVariance D t)

/-- Total amount carried by the propagator with source strength `M`.

    源强度为 `M` 时传播子携带的总量。 -/
def totalAmount (d : ℕ) (M D t : ℝ) : ℝ :=
  ∫ _x : (Fin d → ℝ), M ∂(fickPropagator d D t)

/-- Mean-squared displacement `⟨|X_t|²⟩` of the propagator, i.e. the second
    moment of `|x|²` under `φ/M`.

    传播子的均方位移 `⟨|X_t|²⟩`，即 `|x|²` 在 `φ/M` 下的二阶矩。 -/
def meanSquaredDisplacement (d : ℕ) (D t : ℝ) : ℝ :=
  ∫ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ∂(fickPropagator d D t)

end FICK
