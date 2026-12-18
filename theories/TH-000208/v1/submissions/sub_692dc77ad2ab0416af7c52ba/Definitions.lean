/-
  Definitions for TH-000208 (CONVEXPHASE).

  A binary composition is a real number in [0,1]. Candidate bulk-phase molar
  Gibbs energies are real-valued numerical functions measured in J mol⁻¹.
  The lower convex envelope is represented as the greatest convex lower bound
  of all candidate phase curves on the composition interval.
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function

noncomputable section

namespace CONVEXPHASE

/-- The dimensionless mole-fraction domain for component B. -/
def compositionDomain : Set ℝ := Set.Icc 0 1

/-- A candidate bulk phase with a differentiable molar Gibbs-energy curve on
    the mole-fraction domain. Values are numerical values in J mol⁻¹. -/
structure PhaseCurve where
  g : ℝ → ℝ
  differentiableOn : DifferentiableOn ℝ g compositionDomain

/-- Composition of a two-phase mixture with phase-β mole fraction `lam`. -/
def mixtureComposition (xα xβ lam : ℝ) : ℝ :=
  (1 - lam) * xα + lam * xβ

/-- Molar Gibbs energy of a two-phase mixture; all energy values are in
    J mol⁻¹ and `lam` is a mole (not volume) fraction. -/
def mixtureEnergy (gα gβ : ℝ → ℝ) (xα xβ lam : ℝ) : ℝ :=
  (1 - lam) * gα xα + lam * gβ xβ

/-- Lever-rule phase-β fraction for `xα < x < xβ`. -/
def betaFraction (xα x xβ : ℝ) : ℝ :=
  (x - xα) / (xβ - xα)

/-- Lever-rule phase-α fraction, defined as `1 - betaFraction`. -/
def alphaFraction (xα x xβ : ℝ) : ℝ :=
  1 - betaFraction xα x xβ

/-- Chemical potential of component A obtained from the tangent intercept at
    `x = 0`: `μ_A = g - x g'`. -/
def chemicalPotentialA (C : PhaseCurve) (x : ℝ) : ℝ :=
  C.g x - x * deriv C.g x

/-- Chemical potential of component B obtained from the tangent value at
    `x = 1`: `μ_B = g + (1-x)g'`. -/
def chemicalPotentialB (C : PhaseCurve) (x : ℝ) : ℝ :=
  C.g x + (1 - x) * deriv C.g x

/-- Affine tangent line with slope `m` and intercept `b`. -/
def tangentLine (m b x : ℝ) : ℝ := m * x + b

/-- A feasible two-phase mixture: both contact compositions lie in [0,1] and
    the phase-β mole fraction lies in [0,1]. Phase α has fraction `1-lam`. -/
structure TwoPhaseMixture (ι : Type*) where
  α : ι
  β : ι
  xα : ℝ
  xβ : ℝ
  fractionBeta : ℝ
  xα_mem : xα ∈ compositionDomain
  xβ_mem : xβ ∈ compositionDomain
  fractionBeta_mem : fractionBeta ∈ compositionDomain

namespace TwoPhaseMixture

/-- Overall component-B mole fraction fixed by composition balance. -/
def overallComposition {ι : Type*} (M : TwoPhaseMixture ι) : ℝ :=
  mixtureComposition M.xα M.xβ M.fractionBeta

/-- Molar Gibbs energy of the physical phase mixture, with no interfacial
    contribution. -/
def molarEnergy {ι : Type*} (M : TwoPhaseMixture ι)
    (phases : ι → PhaseCurve) : ℝ :=
  mixtureEnergy (phases M.α).g (phases M.β).g M.xα M.xβ M.fractionBeta

/-- Conservation of overall composition at `x`. -/
def FeasibleAt {ι : Type*} (M : TwoPhaseMixture ι) (x : ℝ) : Prop :=
  M.overallComposition = x

end TwoPhaseMixture

/-- `E` is the lower convex envelope of the candidate phase curves: it is
    convex on [0,1], lies below every phase curve, and is greatest among all
    functions with those two properties. The third conjunct is the variational
    minimality/maximality interface used for relation analysis. -/
def IsLowerConvexEnvelope {ι : Type*} (phases : ι → PhaseCurve)
    (E : ℝ → ℝ) : Prop :=
  ConvexOn ℝ compositionDomain E ∧
  (∀ i x, x ∈ compositionDomain → E x ≤ (phases i).g x) ∧
  (∀ F : ℝ → ℝ, ConvexOn ℝ compositionDomain F →
    (∀ i x, x ∈ compositionDomain → F x ≤ (phases i).g x) →
    ∀ x ∈ compositionDomain, F x ≤ E x)

/-- A global supporting common tangent. It touches the α and β curves at the
    specified points, has the same derivative slope at both contacts, and lies
    below every candidate bulk-phase curve throughout [0,1]. The last field is
    the support condition needed to identify the equilibrium envelope. -/
structure CommonTangent {ι : Type*} (phases : ι → PhaseCurve)
    (α β : ι) (xα xβ m b : ℝ) : Prop where
  xα_mem : xα ∈ compositionDomain
  xβ_mem : xβ ∈ compositionDomain
  slope_α : HasDerivAt (phases α).g m xα
  slope_β : HasDerivAt (phases β).g m xβ
  value_α : (phases α).g xα = tangentLine m b xα
  value_β : (phases β).g xβ = tangentLine m b xβ
  support : ∀ i x, x ∈ compositionDomain → tangentLine m b x ≤ (phases i).g x

/-- Fixed-`T`, fixed-`p` binary bulk-equilibrium model. Composition balance is
    expressed by `TwoPhaseMixture.FeasibleAt`; neglect of interfacial energy is
    represented explicitly by a zero interfacial-energy contribution. -/
structure BulkPhaseModel (ι : Type*) where
  T : ℝ
  p : ℝ
  phases : ι → PhaseCurve
  equilibriumEnergy : ℝ → ℝ
  envelope : IsLowerConvexEnvelope phases equilibriumEnergy
  interfacialEnergy : ℝ
  interfacialEnergy_zero : interfacialEnergy = 0

/-- Unit and reference convention, reusing the shared thermodynamics kernel. -/
def convexPhaseConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "x, lam, g, E, μ_A, μ_B, T, p"
  unit := "x and lam dimensionless; g, E, μ_A, μ_B in J mol⁻¹; T in K; p in Pa"
  reference := "fixed T and p; bulk equilibrium; conserved overall mole composition; zero interfacial-energy contribution; mole fractions, not volume fractions"

end CONVEXPHASE
