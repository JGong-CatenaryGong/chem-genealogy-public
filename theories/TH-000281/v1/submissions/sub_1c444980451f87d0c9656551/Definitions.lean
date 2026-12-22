import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for TH-000281 (CHSPIN)

The real-valued dispersion interface is exactly the normal-mode formula stated on
the Theory Card.  The optional `SpinodalLinearization` structure retains the
free-energy function, its base composition, and the pointwise twice-
differentiability hypothesis; the scalar main theorem exposes all assumptions
used by the algebraic argument directly.

实数值色散接口精确对应 Theory Card 给出的简正模公式。可选的
`SpinodalLinearization` 结构保留自由能函数、基准组成以及逐点二阶可微假设；
标量主定理则直接展示代数论证实际使用的全部假设。
-/

noncomputable section

open ChemLean.Kernel

namespace CHSPIN

/-- The second ordinary derivative of the homogeneous free-energy density. -/
def secondDerivative (f : ℝ → ℝ) (c₀ : ℝ) : ℝ :=
  deriv (deriv f) c₀

/-- Pointwise twice-differentiability, without strengthening the card's local
hypothesis to a global `ContDiff` assumption. -/
def TwiceDifferentiableAt (f : ℝ → ℝ) (c₀ : ℝ) : Prop :=
  DifferentiableAt ℝ f c₀ ∧ DifferentiableAt ℝ (deriv f) c₀

/-- Card-level local-linearization data.  Every physical sign or regularity
assumption is an exported field, and `spinodalLinearization_main` unpacks them. -/
structure SpinodalLinearization where
  freeEnergyDensity : ℝ → ℝ
  baseComposition : ℝ
  mobility : ℝ
  gradientCoefficient : ℝ
  twiceDifferentiable : TwiceDifferentiableAt freeEnergyDensity baseComposition
  mobility_pos : 0 < mobility
  gradientCoefficient_pos : 0 < gradientCoefficient
  curvature_neg : secondDerivative freeEnergyDensity baseComposition < 0

/-- Growth rate $\sigma(k)=-Mk^2[a+\kappa k^2]$, where $a=f''(c_0)$. -/
def growthRate (M κ a k : ℝ) : ℝ :=
  -M * k ^ 2 * (a + κ * k ^ 2)

/-- The positive squared-wavenumber endpoint of the instability band. -/
def criticalSquared (κ a : ℝ) : ℝ :=
  -a / κ

/-- The squared wavenumber of the fastest-growing mode. -/
def fastestSquared (κ a : ℝ) : ℝ :=
  -a / (2 * κ)

/-- The unique positive wavenumber selected by the quartic growth rate. -/
def fastestWavenumber (κ a : ℝ) : ℝ :=
  Real.sqrt (fastestSquared κ a)

/-- The maximum growth rate $M a^2/(4\kappa)$. -/
def peakGrowth (M κ a : ℝ) : ℝ :=
  M * a ^ 2 / (4 * κ)

/-- Dimension of homogeneous free-energy density, $\mathrm{J\,m^{-3}}$. -/
def freeEnergyDensityDimension : Dimension :=
  Dimension.energy - Dimension.volume

/-- Dimension required for $\kappa$ by the displayed free-energy and dispersion
equations, namely $\mathrm{J\,m^{-1}}$. -/
def gradientCoefficientDimension : Dimension :=
  Dimension.energy - Dimension.length

/-- The literal $\mathrm{J\,m}$ dimension printed for $\kappa$ on the card;
retained separately so that the dimensional discrepancy is not hidden. -/
def cardPrintedGradientDimension : Dimension :=
  Dimension.energy + Dimension.length

/-- Mobility dimension $\mathrm{m^5\,J^{-1}\,s^{-1}}$. -/
def mobilityDimension : Dimension :=
  Dimension.pow Dimension.length 5 - Dimension.energy - Dimension.time

/-- Dimension of $k^2$, namely $\mathrm{m^{-2}}$. -/
def squaredWavenumberDimension : Dimension :=
  Dimension.pow Dimension.wavenumber 2

/-- Dimension of the product $M k^2 f''(c_0)$, and hence of $\sigma$. -/
def dispersionDimension : Dimension :=
  mobilityDimension + squaredWavenumberDimension + freeEnergyDensityDimension

/-- Dimension of the gradient-energy contribution
$(\kappa/2)|\nabla c|^2\,dV$; the dimensionless factor $1/2$ is immaterial. -/
def gradientEnergyDimension : Dimension :=
  gradientCoefficientDimension + squaredWavenumberDimension + Dimension.volume

end CHSPIN
