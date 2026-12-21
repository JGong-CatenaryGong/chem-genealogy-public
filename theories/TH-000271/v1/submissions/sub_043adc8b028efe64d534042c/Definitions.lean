import ChemLean.Kernel.Units
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

open scoped Matrix

/-!
# Definitions for Onsager reciprocal symmetry, TH-000271

The real entries below are numerical representatives in coherent SI units.  The
kernel dimension records keep the entropy-production unit and the componentwise
flux--force pairing explicit without pretending that a bare real matrix carries
physical dimensions by itself.

以下实矩阵元是协调 SI 单位下的数值表示。kernel 的量纲记录显式保留熵产生单位以及逐分量的
通量--力配对，而不把裸实矩阵误认为自身带有物理量纲。
-/

namespace ONREC

open ChemLean.Kernel

/-- A finite real vector of thermodynamic forces. -/
abbrev ForceVector (ι : Type*) := ι → ℝ

/-- A finite real vector of conjugate thermodynamic fluxes. -/
abbrev FluxVector (ι : Type*) := ι → ℝ

/-- Linear response `J = L X`, with no affine offset. -/
def phenomenologicalFlux {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) : FluxVector ι :=
  L *ᵥ X

/-- Bilinear irreversible entropy production `σ = ∑ i, J i * X i`. -/
def entropyProduction {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) : ℝ :=
  ∑ i, phenomenologicalFlux L X i * X i

/-- The real matrix quadratic form `Xᵀ L X`. -/
def quadraticForm {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (X : ForceVector ι) : ℝ :=
  X ⬝ᵥ L *ᵥ X

/-- The symmetric part `(L + Lᵀ) / 2`. -/
def symmetricPart {ι : Type*} (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (L + L.transpose)

/-- SI dimension `J K⁻¹ s⁻¹` of an entropy-production rate. -/
def entropyProductionDimension : Dimension :=
  Dimension.entropy - Dimension.time

/-- Coherent-SI unit for entropy production, with conversion factor one. -/
def entropyProductionUnit : SIUnit entropyProductionDimension where
  symbol := "J K^-1 s^-1"
  toSI := 1
  toSI_pos := by norm_num

/-- Human-readable unit and reference convention reused from the shared kernel. -/
def entropyProductionConvention : QuantityConvention where
  symbol := "sigma"
  unit := "J K^-1 s^-1"
  reference := "whole system near equilibrium; conjugate real force-flux pairing"

/-- Component dimensions compatible with `Jᵢ = ∑ⱼ Lᵢⱼ Xⱼ` and `σ = ∑ᵢ JᵢXᵢ`. -/
structure DimensionalPairing (ι : Type*) where
  forceDimension : ι → Dimension
  fluxDimension : ι → Dimension
  coefficientDimension : ι → ι → Dimension
  fluxForce : ∀ i j, coefficientDimension i j + forceDimension j = fluxDimension i
  entropyPair : ∀ i, fluxDimension i + forceDimension i = entropyProductionDimension

/-- A non-vacuous dimension witness with dimensionless forces. -/
def dimensionlessForcePairing (ι : Type*) : DimensionalPairing ι where
  forceDimension := fun _ => 0
  fluxDimension := fun _ => entropyProductionDimension
  coefficientDimension := fun _ _ => entropyProductionDimension
  fluxForce := fun _ _ => Dimension.add_zero _
  entropyPair := fun _ => Dimension.add_zero _

end ONREC
