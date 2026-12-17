import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# TIFE — thermodynamic integration for free-energy differences

Nonrelativistic, classical, finite-configuration canonical ensemble along a
linear coupling path `E(λ) = λ E_A + (1 − λ) E_B`.  The canonical ensemble is
reused from `ChemLean.Kernel.DiscreteEnsemble` (`partitionFunction`, `prob`,
`ensembleAverage`).

Units: energies in J, temperature in K, `k_B` in J·K⁻¹, `β = 1/(k_B T)` in
J⁻¹.  The coupling `λ` is dimensionless; free energy is expressed as
`A(λ) = −(1/β) ln Q(λ) = −k_B T ln Q(λ)`.
-/

namespace TIFE

open scoped BigOperators

/-- Linear coupling path energy `E(λ) = λ E_A + (1 − λ) E_B`. -/
noncomputable def pathEnergy (EA EB : ℝ) (lam : ℝ) : ℝ :=
  lam * EA + (1 - lam) * EB

/-- Derivative of the linear path energy: `∂E/∂λ = E_A − E_B`. -/
def pathDerivative (EA EB : ℝ) : ℝ := EA - EB

/-- Family of finite canonical ensembles along the coupling `λ`, with common
inverse temperature `β > 0` and unit degeneracies. -/
structure CanonicalPath (ι : Type*) [Fintype ι] where
  EA : ι → ℝ
  EB : ι → ℝ
  beta : ℝ
  beta_pos : 0 < beta
  nonempty : Nonempty ι

namespace CanonicalPath

variable {ι : Type*} [Fintype ι] (P : CanonicalPath ι)

/-- Potential energy at coupling `λ`: `E(λ, q) = λ E_A(q) + (1 − λ) E_B(q)`. -/
noncomputable def energy (lam : ℝ) (q : ι) : ℝ :=
  lam * P.EA q + (1 - lam) * P.EB q

/-- The kernel canonical ensemble at coupling `λ` (degeneracy one). -/
noncomputable def ensemble (lam : ℝ) : ChemLean.Kernel.DiscreteEnsemble ι where
  energy := fun q => P.energy lam q
  degeneracy := fun _ => 1
  degeneracy_pos := by intro q; norm_num
  beta := P.beta
  beta_pos := P.beta_pos
  nonempty := P.nonempty

/-- Canonical partition function `Q(λ) = ∑_q e^{−β E(λ,q)}`. -/
noncomputable def Q (lam : ℝ) : ℝ := (P.ensemble lam).partitionFunction

/-- Helmholtz free energy `A(λ) = −(1/β) ln Q(λ) = −k_B T ln Q(λ)`. -/
noncomputable def freeEnergy (lam : ℝ) : ℝ :=
  -(1 / P.beta) * Real.log (P.Q lam)

/-- Energy derivative `∂E/∂λ(q) = E_A(q) − E_B(q)`. -/
def dE (q : ι) : ℝ := P.EA q - P.EB q

/-- Unnormalised Boltzmann sum at coupling `λ`: `∑_q e^{−β E(λ,q)}`. -/
noncomputable def boltzmannSum (lam : ℝ) : ℝ :=
  ∑ q : ι, Real.exp (-(P.beta * P.energy lam q))

/-- Unnormalised derivative sum `∑_q e^{−β E(λ,q)} ∂E/∂λ(q)`. -/
noncomputable def derivativeSum (lam : ℝ) : ℝ :=
  ∑ q : ι, Real.exp (-(P.beta * P.energy lam q)) * P.dE q

/-- Equilibrium average of `∂E/∂λ` at coupling `λ`. -/
noncomputable def avgdE (lam : ℝ) : ℝ := P.derivativeSum lam / P.boltzmannSum lam

/-- Finite-`M` sample average of a property over configurations `q_1, …, q_M`:
`⟨X⟩_M = (1/M) ∑_{i<M} X(q_i)`. -/
noncomputable def sampleAvg (_P : CanonicalPath ι) {M : ℕ} (X : ι → ℝ) (q : Fin M → ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, X (q i)

end CanonicalPath

/-- Energy dimension `M L² T⁻²`. -/
def energyDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.energy

/-- Dimension of the inverse temperature `β = 1/(k_B T)`: `J⁻¹`. -/
def betaDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.energy (-1)

def energyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E", unit := "J", reference := "potential energy of the nuclear configuration" }

def betaConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "β", unit := "1/J", reference := "inverse temperature 1/(k_B T)" }

end TIFE
