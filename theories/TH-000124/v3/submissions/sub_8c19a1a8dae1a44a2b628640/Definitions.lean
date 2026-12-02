/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Definitions module.

  Theory Card (statement_en): For equilibrium states with energies `E_i` and
  `β = (k_B T)⁻¹`, define `Z(β) = ∑_i exp(-β E_i)` and
  `p_i = exp(-β E_i)/Z` wherever Z and the required moments converge.  Then
  `F = -k_B T ln Z`, `U = ⟨E⟩ = -∂_β ln Z`, `S = k_B(ln Z + β U)
  = -k_B ∑_i p_i ln p_i`, and `C_V = (∂U/∂T)_{V,N} = Var(E)/(k_B T²) ≥ 0`.
  The canonical probabilities uniquely maximize Gibbs entropy subject to
  normalization and `∑_i p_i E_i = U`.

  This module fixes the objects of the finite discrete canonical ensemble:

  * `Ensemble` carries the energy levels `E_i`, the inverse temperature
    `β > 0`, and a nonemptiness witness.  It is deliberately the
    non-degenerate case of the shared kernel interface
    `ChemLean.Kernel.DiscreteEnsemble`: `toKernel` maps it to the kernel
    ensemble with constant degeneracy `1`, so the kernel partition
    function, Boltzmann probabilities, and ensemble averages apply
    verbatim.
  * `partitionAt` is the β-parametrized partition function
    `Z(β) = ∑_i exp(-β E_i)`.
  * `probAt`, `meanEnergyAt`, `secondMomentAt`, `varianceAt` encode the
    canonical probabilities, mean energy, second moment, and energy
    variance.
  * `gibbsEntropyOf` is the Gibbs entropy `-∑_i q_i log q_i` of an
    arbitrary probability vector; `gibbsEntropy` specializes it to the
    canonical probabilities.
  * `thermoEntropyAt`, `freeEnergyAt`, `temperature`, `betaOfTemperature`,
    `meanEnergyOfTemperature`, and `heatCapacityAt` encode the
    thermodynamic response quantities.

  The card's convergence qualifier is discharged by the finite index type
  `ι`; every sum below is finite.  All quantities are real numbers in a
  coherent unit system documented in `manifest.json` and `report.json`.
  No physical premise beyond the card's canonical-ensemble definition is
  introduced: the energy levels are held fixed in every derivative, as the
  card requires, and no phase boundary is modelled (finite sums of
  exponentials are smooth and positive).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0.
-/
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

namespace CANON

open scoped BigOperators

/-! ## The finite canonical ensemble -/

/-- A finite canonical ensemble in the non-degenerate case: microstate
    energies `E_i`, inverse temperature `β = 1/(k_B T) > 0`, and a
    nonempty index type.  The index set is finite by typeclass. -/
structure Ensemble (ι : Type*) [Fintype ι] where
  energy : ι → ℝ
  beta : ℝ
  beta_pos : 0 < beta
  nonempty : Nonempty ι

/-- Gibbs entropy `-∑_i q_i log q_i` of an arbitrary probability vector.
    At `q_i = 0` the Lean value `Real.log 0 = 0` makes the summand `0`. -/
noncomputable def gibbsEntropyOf {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  -∑ i : ι, q i * Real.log (q i)

/-- Absolute temperature `T = 1/(k_B β)`. -/
noncomputable def temperature (kB b : ℝ) : ℝ :=
  1 / (kB * b)

/-- Inverse temperature `β = 1/(k_B T)`. -/
noncomputable def betaOfTemperature (kB T : ℝ) : ℝ :=
  1 / (kB * T)

namespace Ensemble

variable {ι : Type*} [Fintype ι]

/-- The underlying shared-kernel ensemble obtained by setting every
    degeneracy to `1`.  This is the precise bridge to
    `ChemLean.Kernel.DiscreteEnsemble`. -/
noncomputable def toKernel (C : Ensemble ι) : ChemLean.Kernel.DiscreteEnsemble ι where
  energy := C.energy
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => one_pos
  beta := C.beta
  beta_pos := C.beta_pos
  nonempty := C.nonempty

@[simp] theorem toKernel_energy (C : Ensemble ι) : C.toKernel.energy = C.energy := rfl

@[simp] theorem toKernel_beta (C : Ensemble ι) : C.toKernel.beta = C.beta := rfl

@[simp] theorem toKernel_degeneracy (C : Ensemble ι) (i : ι) :
    C.toKernel.degeneracy i = 1 := rfl

/-- Partition function at inverse temperature `b`:
    `Z(b) = ∑_i exp(-b E_i)`. -/
noncomputable def partitionAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  ∑ i : ι, Real.exp (-(b * C.energy i))

/-- Canonical (Boltzmann) probability `p_i(b) = exp(-b E_i) / Z(b)`. -/
noncomputable def probAt (C : Ensemble ι) (b : ℝ) (i : ι) : ℝ :=
  Real.exp (-(b * C.energy i)) / C.partitionAt b

/-- Mean energy `U(b) = ⟨E⟩(b) = ∑_i p_i(b) E_i`. -/
noncomputable def meanEnergyAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  ∑ i : ι, C.probAt b i * C.energy i

/-- Second moment `⟨E²⟩(b) = ∑_i p_i(b) E_i²`. -/
noncomputable def secondMomentAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  ∑ i : ι, C.probAt b i * (C.energy i) ^ 2

/-- Energy variance `Var(E) = ⟨E²⟩ - ⟨E⟩²`. -/
noncomputable def varianceAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  C.secondMomentAt b - (C.meanEnergyAt b) ^ 2

/-- Energy variance in squared-deviation form
    `∑_i p_i (E_i - ⟨E⟩)²`. -/
noncomputable def varianceDevAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  ∑ i : ι, C.probAt b i * (C.energy i - C.meanEnergyAt b) ^ 2

/-- Numerator of the mean energy: `∑_i E_i exp(-b E_i)`. -/
noncomputable def weightedEnergyAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  ∑ i : ι, C.energy i * Real.exp (-(b * C.energy i))

/-- Numerator of the second moment: `∑_i E_i² exp(-b E_i)`. -/
noncomputable def weightedEnergySqAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  ∑ i : ι, (C.energy i) ^ 2 * Real.exp (-(b * C.energy i))

/-- Gibbs entropy of the canonical distribution. -/
noncomputable def gibbsEntropy (C : Ensemble ι) (b : ℝ) : ℝ :=
  gibbsEntropyOf (C.probAt b)

/-- Thermodynamic entropy `S = k_B (ln Z + β U)`. -/
noncomputable def thermoEntropyAt (C : Ensemble ι) (kB b : ℝ) : ℝ :=
  kB * (Real.log (C.partitionAt b) + b * C.meanEnergyAt b)

/-- Helmholtz free energy in β-variables: `F = -β⁻¹ ln Z`.  This is
    `-k_B T ln Z` once `β = 1/(k_B T)`. -/
noncomputable def freeEnergyAt (C : Ensemble ι) (b : ℝ) : ℝ :=
  -(Real.log (C.partitionAt b)) / b


/-- Mean energy as a function of temperature, with the energy levels and
    the volume/particle numbers held fixed. -/
noncomputable def meanEnergyOfTemperature (C : Ensemble ι) (kB T : ℝ) : ℝ :=
  C.meanEnergyAt (betaOfTemperature kB T)

/-- Heat capacity `C_V = Var(E)/(k_B T²)`. -/
noncomputable def heatCapacityAt (C : Ensemble ι) (kB b : ℝ) : ℝ :=
  C.varianceAt b / (kB * (temperature kB b) ^ 2)

/-! ## Elementary positivity and normalization -/

theorem partitionAt_pos (C : Ensemble ι) (b : ℝ) : 0 < C.partitionAt b := by
  unfold partitionAt
  have hne : (Finset.univ : Finset ι).Nonempty :=
    Finset.univ_nonempty_iff.mpr C.nonempty
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne

theorem probAt_pos (C : Ensemble ι) (b : ℝ) (i : ι) : 0 < C.probAt b i :=
  div_pos (Real.exp_pos _) (C.partitionAt_pos b)

theorem probAt_nonneg (C : Ensemble ι) (b : ℝ) (i : ι) : 0 ≤ C.probAt b i :=
  le_of_lt (C.probAt_pos b i)

theorem sum_probAt (C : Ensemble ι) (b : ℝ) : ∑ i : ι, C.probAt b i = 1 := by
  unfold probAt
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (C.partitionAt_pos b))

/-! ## Kernel interface: the card's objects are the kernel objects -/

theorem partitionAt_beta_eq_kernel (C : Ensemble ι) :
    C.partitionAt C.beta = C.toKernel.partitionFunction := by
  simp [partitionAt, ChemLean.Kernel.DiscreteEnsemble.partitionFunction,
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, toKernel]

theorem probAt_beta_eq_kernel (C : Ensemble ι) (i : ι) :
    C.probAt C.beta i = C.toKernel.prob i := by
  simp [probAt, partitionAt, ChemLean.Kernel.DiscreteEnsemble.prob,
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction, toKernel]

theorem meanEnergyAt_beta_eq_kernel (C : Ensemble ι) :
    C.meanEnergyAt C.beta = C.toKernel.ensembleAverage C.energy := by
  simp [meanEnergyAt, ChemLean.Kernel.DiscreteEnsemble.ensembleAverage,
    ChemLean.Kernel.DiscreteEnsemble.prob, probAt, partitionAt,
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction, toKernel]

/-! ## Weighted-sum representations -/

theorem meanEnergyAt_eq_weighted_div (C : Ensemble ι) (b : ℝ) :
    C.meanEnergyAt b = C.weightedEnergyAt b / C.partitionAt b := by
  unfold meanEnergyAt weightedEnergyAt
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold probAt
  ring

theorem secondMomentAt_eq_weighted_div (C : Ensemble ι) (b : ℝ) :
    C.secondMomentAt b = C.weightedEnergySqAt b / C.partitionAt b := by
  unfold secondMomentAt weightedEnergySqAt
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold probAt
  ring

theorem varianceAt_eq_weighted (C : Ensemble ι) (b : ℝ) :
    C.varianceAt b = C.weightedEnergySqAt b / C.partitionAt b -
      (C.weightedEnergyAt b / C.partitionAt b) ^ 2 := by
  rw [varianceAt, secondMomentAt_eq_weighted_div, meanEnergyAt_eq_weighted_div]

end Ensemble

end CANON
