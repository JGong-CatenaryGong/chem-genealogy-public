/-
  Definitions for TH-000255 (AIEHET): Amorphous and Disordered Aggregate
  Heterogeneous Confinement.

  Finite heterogeneous local-decay model:
    ι              finite set of local environments,
    w i > 0        positive weights with ∑ i, w i = 1,
    rate i ≥ 0     local decay rates in inverse-time units,
    emission M t = ∑ i, w i * exp(-(rate i * t))  normalized emission trace.

  Derived quantities:
    meanRate M          λ̄ = ∑ i, w i * rate i          (initial log-slope magnitude),
    secondMoment M      ∑ i, w i * (rate i)^2          (initial curvature),
    weightedVariance M  ∑ i, w i * (rate i - λ̄)^2      (rate variance),
    initialSlope M      I'(0),
    initialCurvature M  I''(0),
    curvatureInvariant  I''(0) * I(0) - (I'(0))^2.

  No structural or mechanistic origin of heterogeneity is encoded; the model
  only records a finite distribution of local decay rates.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Classical
open scoped BigOperators

namespace AIEHET

/-- A finite heterogeneous local-decay model. The type `ι` is the finite set
    of local environments, `w i > 0` are positive weights summing to `1`,
    and `rate i ≥ 0` are the local decay rates in inverse-time units. -/
structure DecayModel (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  w_pos : ∀ i, 0 < w i
  w_sum : ∑ i : ι, w i = 1
  rate : ι → ℝ
  rate_nonneg : ∀ i, 0 ≤ rate i

/-- Normalized emission trace `I(t) = ∑ i, w i * exp(-(rate i * t))`.
    The physical domain is `t ≥ 0`; the formula is stated on all real `t`,
    and every card claim below concerns the initial point `t = 0`. -/
def emission {ι : Type*} [Fintype ι] (M : DecayModel ι) (t : ℝ) : ℝ :=
  ∑ i : ι, M.w i * Real.exp (-(M.rate i * t))

/-- Mean local decay rate `λ̄ = ∑ i, w i * rate i`, i.e. the magnitude of the
    initial logarithmic slope. -/
def meanRate {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  ∑ i : ι, M.w i * M.rate i

/-- Second moment of the local decay rates `∑ i, w i * (rate i)^2`. -/
def secondMoment {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  ∑ i : ι, M.w i * (M.rate i) ^ 2

/-- Weighted variance of the local decay rates
    `Var_w(λ) = ∑ i, w i * (rate i - λ̄)^2`. -/
def weightedVariance {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  ∑ i : ι, M.w i * (M.rate i - meanRate M) ^ 2

/-- Initial derivative `I'(0)` of the normalized emission trace. -/
def initialSlope {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  deriv (emission M) 0

/-- Initial second derivative `I''(0)` of the normalized emission trace. -/
def initialCurvature {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  deriv (deriv (emission M)) 0

/-- Curvature invariant `I''(0) * I(0) - (I'(0))^2` appearing in the card. -/
def curvatureInvariant {ι : Type*} [Fintype ι] (M : DecayModel ι) : ℝ :=
  initialCurvature M * emission M 0 - (initialSlope M) ^ 2

/-- Unit and reference-state convention for the finite heterogeneous decay
    model, reusing the kernel `ChemLean.Kernel.Units.QuantityConvention`. -/
def aiehetConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "I(t), λ_i, w_i"
  unit := "t in seconds; λ_i in inverse seconds (s⁻¹); weights w_i and normalized emission I(t) dimensionless"
  reference := "initial time t = 0 with normalized emission I(0) = 1; finite positive weights w_i with ∑ i, w_i = 1; no thermodynamic standard state is introduced"

end AIEHET
