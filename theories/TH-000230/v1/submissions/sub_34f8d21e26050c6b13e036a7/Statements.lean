import Definitions

/-!
# TIFE — statements
-/

set_option linter.unusedVariables false

namespace TIFE

open scoped BigOperators

/-- Endpoints of the linear coupling path: `E(0) = E_B`, `E(1) = E_A`. -/
def endpointStatement (EA EB : ℝ) : Prop :=
  pathEnergy EA EB 0 = EB ∧ pathEnergy EA EB 1 = EA

/-- The path energy has derivative `∂E/∂λ = E_A − E_B` at every `λ`. -/
def pathDerivativeStatement (EA EB : ℝ) : Prop :=
  ∀ lam : ℝ, HasDerivAt (pathEnergy EA EB) (pathDerivative EA EB) lam

/-- Fundamental theorem of calculus without entropy:
`∫₀¹ ∂E/∂λ dλ = E(1) − E(0)`. -/
def ftcStatement (EA EB : ℝ) : Prop :=
  ∫ lam in (0 : ℝ)..1, pathDerivative EA EB = pathEnergy EA EB 1 - pathEnergy EA EB 0

/-- The equilibrium average `avgdE` equals the kernel ensemble average. -/
def avgEnsembleStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : CanonicalPath ι) (lam : ℝ),
    P.avgdE lam = (P.ensemble lam).ensembleAverage P.dE

/-- `∂A/∂λ = ⟨∂E/∂λ⟩_λ`: the derivative of the free energy equals the ensemble
average of the energy derivative at every coupling `λ`. -/
def freeEnergyDerivativeStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : CanonicalPath ι) (lam : ℝ),
    HasDerivAt P.freeEnergy (P.avgdE lam) lam

/-- Thermodynamic integration formula:
`A(1) − A(0) = ∫₀¹ ⟨∂E/∂λ⟩ dλ`. -/
def tiStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : CanonicalPath ι),
    P.freeEnergy 1 - P.freeEnergy 0 = ∫ lam in (0 : ℝ)..1, P.avgdE lam

/-- Finite-`M` sample identity: for any `M` configurations,
`∫₀¹ ⟨∂E/∂λ⟩_M dλ = ⟨E_A − E_B⟩_M`. -/
def sampleStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : CanonicalPath ι) (M : ℕ) (q : Fin M → ι),
    ∫ lam in (0 : ℝ)..1, P.sampleAvg P.dE q =
      P.sampleAvg (fun x => P.EA x - P.EB x) q

/-- Composite result. -/
def ResultStatement : Prop :=
  (∀ EA EB : ℝ, endpointStatement EA EB) ∧
  (∀ EA EB : ℝ, pathDerivativeStatement EA EB) ∧
  (∀ EA EB : ℝ, ftcStatement EA EB) ∧
  avgEnsembleStatement ∧ freeEnergyDerivativeStatement ∧ tiStatement ∧ sampleStatement

end TIFE
