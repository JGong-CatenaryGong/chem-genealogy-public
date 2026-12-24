/-
Source: theory_no TH-000124, version 3, submission_id sub_8c19a1a8dae1a44a2b628640.
Faithful interface copy: all declarations, namespaces and signatures from the
accepted left formalization (Definitions.lean, Proofs/Basic.lean,
Proofs/Entropy.lean, Proofs/Examples.lean, Statements.lean) are preserved unchanged.
-/
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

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

/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Proofs.Basic: energy variance, differentiation of the partition function,
  and the heat-capacity response identity.

  Contents:
  * the squared-deviation representation of the energy variance and its
    nonnegativity;
  * the β-derivative of `Z(β)`, of `∑ E_i exp(-β E_i)`, of `ln Z(β)`, and
    of the mean energy `U(β)`; the last is `-Var(E)`;
  * the chain rule to temperature `T = 1/(k_B β)`, giving
    `(∂U/∂T) = Var(E)/(k_B T²) = C_V`;
  * the β²-form and nonnegativity of the heat capacity;
  * the free-energy identity `F = -k_B T ln Z` in β-variables.

  The energy levels `E_i` are held fixed throughout, exactly as the card's
  "fixed energy levels when differentiating" condition requires.  The
  index type is finite, so all sums and derivatives are those of finite
  sums of exponentials and no convergence or phase-boundary issue arises.
-/

set_option maxHeartbeats 800000

namespace CANON

open scoped BigOperators

namespace Ensemble

variable {ι : Type*} [Fintype ι]

/-! ## Variance: squared-deviation form and nonnegativity -/

/-- Expanding the squared deviation gives
    `∑ p_i (E_i - U)² = ⟨E²⟩ - ⟨E⟩²`. -/
theorem varianceDevAt_eq (C : Ensemble ι) (b : ℝ) :
    C.varianceDevAt b = C.secondMomentAt b - (C.meanEnergyAt b) ^ 2 := by
  unfold varianceDevAt secondMomentAt meanEnergyAt
  have hterm : ∀ i : ι,
      C.probAt b i * (C.energy i - C.meanEnergyAt b) ^ 2 =
        C.probAt b i * (C.energy i) ^ 2 -
          2 * C.meanEnergyAt b * (C.probAt b i * C.energy i) +
          (C.meanEnergyAt b) ^ 2 * C.probAt b i := by
    intro i
    ring
  calc C.varianceDevAt b
      = ∑ i : ι, (C.probAt b i * (C.energy i) ^ 2 -
          2 * C.meanEnergyAt b * (C.probAt b i * C.energy i) +
          (C.meanEnergyAt b) ^ 2 * C.probAt b i) := by
        unfold varianceDevAt
        exact Finset.sum_congr rfl (fun i _ => hterm i)
    _ = C.secondMomentAt b - (C.meanEnergyAt b) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, C.sum_probAt]
        unfold secondMomentAt meanEnergyAt
        ring

theorem varianceAt_eq_dev (C : Ensemble ι) (b : ℝ) :
    C.varianceAt b = C.varianceDevAt b := by
  unfold varianceAt
  rw [varianceDevAt_eq]

/-- The energy variance is nonnegative. -/
theorem varianceAt_nonneg (C : Ensemble ι) (b : ℝ) : 0 ≤ C.varianceAt b := by
  rw [varianceAt_eq_dev]
  unfold varianceDevAt
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (le_of_lt (C.probAt_pos b i)) (sq_nonneg _))

/-! ## Derivatives with respect to inverse temperature -/

/-- Derivative of `exp(-b c)` in `b`. -/
private theorem hasDerivAt_exp_neg_mul (c b : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x * c)))
      (Real.exp (-(b * c)) * (-c)) b := by
  have hlin : HasDerivAt (fun x : ℝ => -(x * c)) (-c) b := by
    have h0 : HasDerivAt (fun x : ℝ => (-c) * x) (-c) b :=
      hasDerivAt_const_mul (-c)
    convert h0 using 1
    ext x
    ring
  simpa using hlin.exp

/-- `Z'(β) = -∑ E_i exp(-β E_i)`. -/
theorem hasDerivAt_partitionAt (C : Ensemble ι) (b : ℝ) :
    HasDerivAt (fun x => C.partitionAt x) (-(C.weightedEnergyAt b)) b := by
  have h : ∀ i : ι, HasDerivAt (fun x : ℝ => Real.exp (-(x * C.energy i)))
      (Real.exp (-(b * C.energy i)) * (-(C.energy i))) b :=
    fun i => hasDerivAt_exp_neg_mul (C.energy i) b
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i x => Real.exp (-(x * C.energy i)))
      (A' := fun i => Real.exp (-(b * C.energy i)) * (-(C.energy i)))
      (fun i _ => h i)
  convert hsum using 1
  · ext x
    rfl
  · unfold weightedEnergyAt
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- `(∑ E_i exp(-β E_i))' = -∑ E_i² exp(-β E_i)`. -/
theorem hasDerivAt_weightedEnergyAt (C : Ensemble ι) (b : ℝ) :
    HasDerivAt (fun x => C.weightedEnergyAt x) (-(C.weightedEnergySqAt b)) b := by
  have h : ∀ i : ι,
      HasDerivAt (fun x : ℝ => C.energy i * Real.exp (-(x * C.energy i)))
        (C.energy i * (Real.exp (-(b * C.energy i)) * (-(C.energy i)))) b := by
    intro i
    exact (hasDerivAt_exp_neg_mul (C.energy i) b).const_mul (C.energy i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i x => C.energy i * Real.exp (-(x * C.energy i)))
      (A' := fun i => C.energy i * (Real.exp (-(b * C.energy i)) * (-(C.energy i))))
      (fun i _ => h i)
  convert hsum using 1
  · ext x
    rfl
  · unfold weightedEnergySqAt
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- `∂_β ln Z = -⟨E⟩`: the mean energy is minus the β-derivative of
    `ln Z`. -/
theorem hasDerivAt_logPartitionAt (C : Ensemble ι) (b : ℝ) :
    HasDerivAt (fun x => Real.log (C.partitionAt x)) (-(C.meanEnergyAt b)) b := by
  have hlog := (C.hasDerivAt_partitionAt b).log (ne_of_gt (C.partitionAt_pos b))
  have hval : (-(C.weightedEnergyAt b)) / C.partitionAt b = -(C.meanEnergyAt b) := by
    rw [C.meanEnergyAt_eq_weighted_div b]
    ring
  rwa [hval] at hlog

/-- `U'(β) = -Var(E)`: the mean energy decreases with inverse temperature
    at a rate equal to minus the energy variance. -/
theorem hasDerivAt_meanEnergyAt (C : Ensemble ι) (b : ℝ) :
    HasDerivAt (fun x => C.meanEnergyAt x) (-(C.varianceAt b)) b := by
  have hquot := (C.hasDerivAt_weightedEnergyAt b).div
    (C.hasDerivAt_partitionAt b) (ne_of_gt (C.partitionAt_pos b))
  have hfun : ((fun x => C.weightedEnergyAt x) / (fun x => C.partitionAt x)) =
      fun x => C.meanEnergyAt x := by
    funext x
    exact (C.meanEnergyAt_eq_weighted_div x).symm
  rw [hfun] at hquot
  convert hquot using 1
  rw [C.varianceAt_eq_weighted b]
  field_simp [ne_of_gt (C.partitionAt_pos b)]
  ring

/-- `U` written at the inverse temperature corresponding to `T`:
    `U(T) = U(1/(k_B T))`. -/
theorem meanEnergyOfTemperature_eq (C : Ensemble ι) (kB T : ℝ) :
    C.meanEnergyOfTemperature kB T = C.meanEnergyAt (1 / (kB * T)) := rfl

/-- Elementary algebra used in the chain rule: the product of the two
    negative derivatives is `A/(k_B T²)`. -/
private theorem neg_mul_neg_inv (A kB T : ℝ) (hk : kB ≠ 0) (hT : T ≠ 0) :
    (-A) * (-(1 / (kB * T ^ 2))) = A / (kB * T ^ 2) := by
  field_simp [hk, hT]

/-- `β = 1/(k_B T)` as a function of `T` has derivative
    `-1/(k_B T²)`. -/
theorem hasDerivAt_betaOfTemperature (kB T : ℝ) (hk : kB ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T' => betaOfTemperature kB T') (-(1 / (kB * T ^ 2))) T := by
  have hlin : HasDerivAt (fun T' : ℝ => kB * T') kB T := by
    simpa using (hasDerivAt_id T).const_mul kB
  have hinv : HasDerivAt (fun T' : ℝ => (kB * T')⁻¹) (-kB / (kB * T) ^ 2) T :=
    hlin.inv (mul_ne_zero hk hT)
  have hval : -kB / (kB * T) ^ 2 = -(1 / (kB * T ^ 2)) := by
    field_simp [hk, hT]
  rw [hval] at hinv
  simpa [betaOfTemperature, one_div] using hinv

/-- The two temperature conversions are inverse to each other when
    `k_B ≠ 0` and `β ≠ 0`. -/
theorem betaOfTemperature_temperature (kB b : ℝ) (hk : kB ≠ 0) (hb : b ≠ 0) :
    betaOfTemperature kB (temperature kB b) = b := by
  unfold betaOfTemperature temperature
  field_simp [hk, hb]

/-- Chain rule to temperature: `(∂U/∂T)_{V,N} = Var(E)/(k_B T²)`.  The
    energy levels and the occupation numbers are held fixed, which is
    exactly the `(V,N)`-fixed partial derivative of the card. -/
theorem hasDerivAt_meanEnergyOfTemperature (C : Ensemble ι) (kB : ℝ)
    (hk : 0 < kB) (T : ℝ) (hT : 0 < T) :
    HasDerivAt (fun T' => C.meanEnergyOfTemperature kB T')
      (C.varianceAt (betaOfTemperature kB T) / (kB * T ^ 2)) T := by
  have hbeta := hasDerivAt_betaOfTemperature kB T (ne_of_gt hk) (ne_of_gt hT)
  have hU := C.hasDerivAt_meanEnergyAt (betaOfTemperature kB T)
  have hcomp := hU.comp (h := fun T' => betaOfTemperature kB T') (x := T) hbeta
  have hderiv : (-(C.varianceAt (betaOfTemperature kB T))) *
      (-(1 / (kB * T ^ 2))) =
        C.varianceAt (betaOfTemperature kB T) / (kB * T ^ 2) :=
    neg_mul_neg_inv (C.varianceAt (betaOfTemperature kB T)) kB T
      (ne_of_gt hk) (ne_of_gt hT)
  rw [hderiv] at hcomp
  convert hcomp using 1
  ext T'
  rfl

/-! ## Heat capacity and free energy -/

/-- `C_V = Var(E)/(k_B T²)` written in the equivalent β-form
    `k_B β² Var(E)`. -/
theorem heatCapacityAt_eq (C : Ensemble ι) (kB b : ℝ) (hk : kB ≠ 0) (hb : b ≠ 0) :
    C.heatCapacityAt kB b = kB * b ^ 2 * C.varianceAt b := by
  unfold heatCapacityAt temperature
  field_simp [hk, hb]

/-- The heat capacity is nonnegative: it is the variance divided by
    `k_B T² > 0`. -/
theorem heatCapacityAt_nonneg (C : Ensemble ι) (kB b : ℝ) (hk : 0 < kB) (hb : 0 < b) :
    0 ≤ C.heatCapacityAt kB b := by
  rw [C.heatCapacityAt_eq kB b (ne_of_gt hk) (ne_of_gt hb)]
  exact mul_nonneg (mul_nonneg (le_of_lt hk) (sq_nonneg b)) (C.varianceAt_nonneg b)

/-- The card's heat-capacity identity at its own temperature:
    `(∂U/∂T) = C_V = Var(E)/(k_B T²)` with `T = 1/(k_B β)`. -/
theorem hasDerivAt_meanEnergy_temperature (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    HasDerivAt (fun T => C.meanEnergyOfTemperature kB T)
      (C.heatCapacityAt kB C.beta) (temperature kB C.beta) := by
  have hT : 0 < temperature kB C.beta := by
    unfold temperature
    exact div_pos one_pos (mul_pos hk C.beta_pos)
  have h := C.hasDerivAt_meanEnergyOfTemperature kB hk (temperature kB C.beta) hT
  have hbeta : betaOfTemperature kB (temperature kB C.beta) = C.beta :=
    betaOfTemperature_temperature kB C.beta (ne_of_gt hk) (ne_of_gt C.beta_pos)
  rw [hbeta] at h
  unfold heatCapacityAt
  exact h

/-- `F = -k_B T ln Z` with `T = 1/(k_B β)`, for positive `k_B` and
    `β > 0`. -/
theorem freeEnergyAt_eq (C : Ensemble ι) (kB b : ℝ) (hk : kB ≠ 0) (hb : b ≠ 0) :
    C.freeEnergyAt b = -kB * temperature kB b * Real.log (C.partitionAt b) := by
  unfold freeEnergyAt temperature
  field_simp [hk, hb]

end Ensemble

end CANON

/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Proofs.Entropy: the entropy identities and the maximum-Gibbs-entropy
  characterization of the canonical ensemble.

  Contents:
  * `ln p_i = -β E_i - ln Z` and the identity
    `-∑ p_i ln p_i = ln Z + β U`, hence `S = k_B(ln Z + β U)
    = -k_B ∑ p_i ln p_i`;
  * the Gibbs/Kullback-Leibler inequality
    `∑ q_i ln(q_i/p_i) ≥ 0` for any probability vector `q`, proved with
    `Real.log_le_sub_one_of_pos` termwise;
  * the identity `KL(q‖p) = G(p) - G(q)` for `q` with the same mean
    energy, and its equality case `KL = 0 ↔ q = p`;
  * the unique-maximization theorem: the canonical distribution uniquely
    maximizes `-∑ q_i ln q_i` subject to `∑ q_i = 1` and
    `∑ q_i E_i = U`.

  The finite index type removes all convergence hypotheses.  The mean
  energy constraint is the card's `∑_i p_i E_i = U`; the canonical `p` is
  proved admissible separately.  No physical bridge premise is introduced.
-/

set_option maxHeartbeats 800000

namespace CANON

open scoped BigOperators

namespace Ensemble

variable {ι : Type*} [Fintype ι]

/-! ## Entropy of the canonical distribution -/

theorem gibbsEntropy_eq_neg_sum (C : Ensemble ι) (b : ℝ) :
    C.gibbsEntropy b =
      -∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := rfl

/-- `ln p_i = -β E_i - ln Z`. -/
theorem log_probAt_eq (C : Ensemble ι) (b : ℝ) (i : ι) :
    Real.log (C.probAt b i) =
      -(b * C.energy i) - Real.log (C.partitionAt b) := by
  rw [probAt, Real.log_div (ne_of_gt (Real.exp_pos _))
    (ne_of_gt (C.partitionAt_pos b)), Real.log_exp]

/-- `-∑ p_i ln p_i = ln Z + β U`. -/
theorem gibbsEntropy_eq_log_add (C : Ensemble ι) (b : ℝ) :
    C.gibbsEntropy b = Real.log (C.partitionAt b) + b * C.meanEnergyAt b := by
  unfold gibbsEntropy gibbsEntropyOf
  have hterm : ∀ i : ι, C.probAt b i * Real.log (C.probAt b i) =
      C.probAt b i * (-(b * C.energy i) - Real.log (C.partitionAt b)) := by
    intro i
    rw [C.log_probAt_eq b i]
  calc -∑ i : ι, C.probAt b i * Real.log (C.probAt b i)
      = -∑ i : ι, C.probAt b i *
          (-(b * C.energy i) - Real.log (C.partitionAt b)) := by
        rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    _ = Real.log (C.partitionAt b) + b * C.meanEnergyAt b := by
        have hsplit : ∀ i : ι,
            C.probAt b i * (-(b * C.energy i) - Real.log (C.partitionAt b)) =
              -(b * (C.probAt b i * C.energy i)) -
                Real.log (C.partitionAt b) * C.probAt b i := by
          intro i
          ring
        rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, C.sum_probAt]
        unfold meanEnergyAt
        ring

/-- `S = k_B(ln Z + β U)`. -/
theorem thermoEntropyAt_eq (C : Ensemble ι) (kB b : ℝ) :
    C.thermoEntropyAt kB b = kB * C.gibbsEntropy b := by
  unfold thermoEntropyAt
  rw [C.gibbsEntropy_eq_log_add]

/-- `S = -k_B ∑ p_i ln p_i`. -/
theorem thermoEntropy_eq_neg_sum (C : Ensemble ι) (kB b : ℝ) :
    C.thermoEntropyAt kB b =
      -kB * ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
  rw [C.thermoEntropyAt_eq, C.gibbsEntropy_eq_neg_sum]
  ring

/-! ## Gibbs' inequality and the maximum-entropy characterization -/

/-- The Kullback-Leibler form `∑ q_i ln(q_i/p_i)` of the canonical
    probabilities. -/
noncomputable def klDiv (C : Ensemble ι) (b : ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i : ι, q i * Real.log (q i / C.probAt b i)

/-- For any probability vector `q`, `q_i log(q_i/p_i) ≥ q_i - p_i`;
    this is the termwise Gibbs inequality. -/
theorem log_div_prob_le (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (i : ι) :
    q i - C.probAt b i ≤ q i * Real.log (q i / C.probAt b i) := by
  have hp := C.probAt_pos b i
  by_cases hq : q i = 0
  · simp only [hq, zero_mul, zero_sub]
    exact neg_nonpos.mpr (le_of_lt hp)
  · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
    have hratio : 0 < C.probAt b i / q i := div_pos hp hqpos
    have hlog := Real.log_le_sub_one_of_pos hratio
    have hmul : q i * Real.log (C.probAt b i / q i) ≤
        q i * (C.probAt b i / q i - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hqpos)
    have hqp : q i * (C.probAt b i / q i - 1) = C.probAt b i - q i := by
      field_simp [ne_of_gt hqpos]
    rw [hqp] at hmul
    have hlog_eq : q i * Real.log (q i / C.probAt b i) =
        -q i * Real.log (C.probAt b i / q i) := by
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hp),
        Real.log_div (ne_of_gt hp) (ne_of_gt hqpos)]
      ring
    rw [hlog_eq]
    linarith

/-- Strict form of the termwise Gibbs inequality when `q_i ≠ p_i`. -/
theorem log_div_prob_lt (C : Ensemble ι) (b : ℝ) {q : ι → ℝ} (i : ι)
    (hqpos : 0 < q i) (hne : q i ≠ C.probAt b i) :
    q i - C.probAt b i < q i * Real.log (q i / C.probAt b i) := by
  have hp := C.probAt_pos b i
  have hratio : 0 < C.probAt b i / q i := div_pos hp hqpos
  have hratio_ne : C.probAt b i / q i ≠ 1 := by
    intro h
    have hpq : C.probAt b i = q i := by
      field_simp [ne_of_gt hqpos] at h
      linarith
    exact hne hpq.symm
  have hlog := Real.log_lt_sub_one_of_pos hratio hratio_ne
  have hmul : q i * Real.log (C.probAt b i / q i) <
      q i * (C.probAt b i / q i - 1) :=
    mul_lt_mul_of_pos_left hlog hqpos
  have hqp : q i * (C.probAt b i / q i - 1) = C.probAt b i - q i := by
    field_simp [ne_of_gt hqpos]
  rw [hqp] at hmul
  have hlog_eq : q i * Real.log (q i / C.probAt b i) =
      -q i * Real.log (C.probAt b i / q i) := by
    rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hp),
      Real.log_div (ne_of_gt hp) (ne_of_gt hqpos)]
    ring
  rw [hlog_eq]
  linarith

/-- `KL(q‖p) ≥ 0` for every probability vector `q`. -/
theorem klDiv_nonneg (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    0 ≤ C.klDiv b q := by
  unfold klDiv
  have hle : ∑ i : ι, (q i - C.probAt b i) ≤
      ∑ i : ι, q i * Real.log (q i / C.probAt b i) :=
    Finset.sum_le_sum (fun i _ => C.log_div_prob_le b hq0 i)
  have hsum : ∑ i : ι, (q i - C.probAt b i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, C.sum_probAt]
    ring
  linarith

/-- For a probability vector with the canonical mean energy,
    `∑ q_i ln p_i = ∑ p_i ln p_i`. -/
theorem sum_q_log_prob_eq (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b) :
    ∑ i : ι, q i * Real.log (C.probAt b i) =
      ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
  have hq : ∑ i : ι, q i *
        (-(b * C.energy i) - Real.log (C.partitionAt b)) =
      -b * C.meanEnergyAt b - Real.log (C.partitionAt b) := by
    have hsplit : ∀ i : ι,
        q i * (-(b * C.energy i) - Real.log (C.partitionAt b)) =
          -(b * (q i * C.energy i)) - Real.log (C.partitionAt b) * q i := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hq1, hm]
    ring
  have hp : ∑ i : ι, C.probAt b i *
        (-(b * C.energy i) - Real.log (C.partitionAt b)) =
      -b * C.meanEnergyAt b - Real.log (C.partitionAt b) := by
    have hsplit : ∀ i : ι,
        C.probAt b i * (-(b * C.energy i) - Real.log (C.partitionAt b)) =
          -(b * (C.probAt b i * C.energy i)) -
            Real.log (C.partitionAt b) * C.probAt b i := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, C.sum_probAt]
    unfold meanEnergyAt
    ring
  calc ∑ i : ι, q i * Real.log (C.probAt b i)
      = ∑ i : ι, q i *
          (-(b * C.energy i) - Real.log (C.partitionAt b)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [C.log_probAt_eq b i]
    _ = -b * C.meanEnergyAt b - Real.log (C.partitionAt b) := hq
    _ = ∑ i : ι, C.probAt b i *
          (-(b * C.energy i) - Real.log (C.partitionAt b)) := hp.symm
    _ = ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [C.log_probAt_eq b i]

/-- `KL(q‖p) = G(p) - G(q)` when `q` is normalized with the canonical
    mean energy. -/
theorem klDiv_eq_gibbsEntropy_sub (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b) :
    C.klDiv b q = C.gibbsEntropy b - gibbsEntropyOf q := by
  unfold klDiv
  have hterm : ∀ i : ι, q i * Real.log (q i / C.probAt b i) =
      q i * Real.log (q i) - q i * Real.log (C.probAt b i) := by
    intro i
    by_cases hq : q i = 0
    · simp [hq]
    · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt (C.probAt_pos b i))]
      ring
  calc ∑ i : ι, q i * Real.log (q i / C.probAt b i)
      = ∑ i : ι,
          (q i * Real.log (q i) - q i * Real.log (C.probAt b i)) := by
        exact Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i : ι, q i * Real.log (q i) -
          ∑ i : ι, q i * Real.log (C.probAt b i) := by
        rw [Finset.sum_sub_distrib]
    _ = ∑ i : ι, q i * Real.log (q i) -
          ∑ i : ι, C.probAt b i * Real.log (C.probAt b i) := by
        rw [C.sum_q_log_prob_eq b hq1 hm]
    _ = C.gibbsEntropy b - gibbsEntropyOf q := by
        unfold gibbsEntropy gibbsEntropyOf
        ring

/-- `KL(q‖p) = 0` exactly when `q` is the canonical distribution. -/
theorem klDiv_eq_zero_iff (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    C.klDiv b q = 0 ↔ q = C.probAt b := by
  constructor
  · intro hkl
    unfold klDiv at hkl
    have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ q i * Real.log (q i / C.probAt b i) - (q i - C.probAt b i) := by
      intro i _
      linarith [C.log_div_prob_le b hq0 i]
    have hsum_diff : ∑ i : ι,
        (q i * Real.log (q i / C.probAt b i) -
          (q i - C.probAt b i)) = 0 := by
      rw [Finset.sum_sub_distrib, hkl, Finset.sum_sub_distrib, hq1,
        C.sum_probAt]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_diff
    funext i
    have hi := hzero i (Finset.mem_univ i)
    by_cases hq : q i = 0
    · have hp := C.probAt_pos b i
      have hpi : C.probAt b i = 0 := by
        simpa [hq] using hi
      linarith
    · have hqpos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hq)
      by_contra hne
      have hlt := C.log_div_prob_lt b i hqpos hne
      linarith
  · intro hq
    rw [hq]
    unfold klDiv
    apply Finset.sum_eq_zero
    intro i _
    rw [div_self (ne_of_gt (C.probAt_pos b i))]
    simp

/-- Maximum-entropy inequality: every probability vector with the
    canonical mean energy has Gibbs entropy at most that of the canonical
    distribution. -/
theorem gibbsEntropy_le_canonical (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b) :
    gibbsEntropyOf q ≤ C.gibbsEntropy b := by
  have hkl := C.klDiv_nonneg b hq0 hq1
  rw [C.klDiv_eq_gibbsEntropy_sub b hq0 hq1 hm] at hkl
  linarith

/-- Equality case: if a probability vector with the canonical mean energy
    attains the canonical entropy, it is the canonical distribution. -/
theorem eq_probAt_of_gibbsEntropy_eq (C : Ensemble ι) (b : ℝ) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt b)
    (heq : gibbsEntropyOf q = C.gibbsEntropy b) :
    q = C.probAt b := by
  have hkl0 : C.klDiv b q = 0 := by
    rw [C.klDiv_eq_gibbsEntropy_sub b hq0 hq1 hm, ← heq]
    ring
  exact (C.klDiv_eq_zero_iff b hq0 hq1).mp hkl0

/-- The canonical probabilities are admissible: positive, normalized, and
    of mean energy `U`. -/
theorem canonical_admissible (C : Ensemble ι) :
    (∀ i, 0 ≤ C.probAt C.beta i) ∧
      (∑ i : ι, C.probAt C.beta i = 1) ∧
      (∑ i : ι, C.probAt C.beta i * C.energy i = C.meanEnergyAt C.beta) :=
  ⟨fun i => C.probAt_nonneg C.beta i, C.sum_probAt C.beta, rfl⟩

/-- The canonical ensemble uniquely maximizes the Gibbs entropy subject to
    normalization `∑ q_i = 1` and the mean-energy constraint
    `∑ q_i E_i = U`.  This is the card's maximum-entropy characterization,
    with the inequality and the equality case combined. -/
theorem canonical_maximizes_gibbsEntropy (C : Ensemble ι) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt C.beta) :
    gibbsEntropyOf q ≤ C.gibbsEntropy C.beta ∧
      (gibbsEntropyOf q = C.gibbsEntropy C.beta ↔ q = C.probAt C.beta) := by
  constructor
  · exact C.gibbsEntropy_le_canonical C.beta hq0 hq1 hm
  · constructor
    · intro heq
      exact C.eq_probAt_of_gibbsEntropy_eq C.beta hq0 hq1 hm heq
    · intro hq
      rw [hq]
      rfl

end Ensemble

end CANON

/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Concrete non-triviality witnesses.

  * A two-level system with energies `0` and `1` at `β = log 2`:
    `Z = 3/2`, `U = 1/3`, `⟨E²⟩ = 1/3`, `Var(E) = 2/9`, and the heat
    capacity is strictly positive.  These are genuine numerical values,
    not definitional unfoldings.
  * A three-level system with energies `0, 1, 2` at `β = log 2`:
    `p = (4/7, 2/7, 1/7)` and `U = 4/7`.  The alternative probability
    vector `q = (5/7, 0, 2/7)` has the same normalization and mean but is
    not canonical, so the maximum-entropy theorem's strict inequality
    holds at `q`.  This witnesses that the uniqueness clause is not
    vacuous.
-/

set_option maxHeartbeats 800000

namespace CANON

namespace Examples

open scoped BigOperators

/-! ## Two-level system -/

/-- Energies `0` and `1` on the two microstates `false` and `true`. -/
def twoLevelEnergy : Bool → ℝ
  | false => 0
  | true => 1

/-- The two-level canonical ensemble at inverse temperature `β`. -/
noncomputable abbrev twoLevel (β : ℝ) (hβ : 0 < β) : Ensemble Bool :=
  { energy := twoLevelEnergy, beta := β, beta_pos := hβ, nonempty := ⟨false⟩ }

theorem exp_neg_log_two : Real.exp (-(Real.log 2)) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem exp_neg_two_log_two : Real.exp (-(Real.log 2 * 2)) = 1 / 4 := by
  rw [show -(Real.log 2 * 2) = -(Real.log 2) + -(Real.log 2) by ring,
    Real.exp_add, exp_neg_log_two]
  norm_num

theorem twoLevel_partition :
    (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).partitionAt (Real.log 2) = 3 / 2 := by
  unfold Ensemble.partitionAt
  simp [twoLevelEnergy, exp_neg_log_two]
  norm_num

theorem twoLevel_mean :
    (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).meanEnergyAt (Real.log 2) = 1 / 3 := by
  have hZ := twoLevel_partition
  unfold Ensemble.meanEnergyAt Ensemble.probAt
  simp [twoLevelEnergy, hZ, exp_neg_log_two]
  norm_num

theorem twoLevel_second :
    (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).secondMomentAt (Real.log 2) = 1 / 3 := by
  have hZ := twoLevel_partition
  unfold Ensemble.secondMomentAt Ensemble.probAt
  simp [twoLevelEnergy, hZ, exp_neg_log_two]
  norm_num

theorem twoLevel_variance :
    (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).varianceAt (Real.log 2) = 2 / 9 := by
  unfold Ensemble.varianceAt
  rw [twoLevel_second, twoLevel_mean]
  norm_num

/-- The two-level heat capacity is strictly positive at `β = log 2`. -/
theorem twoLevel_heatCapacity_pos (kB : ℝ) (hk : 0 < kB) :
    0 < (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).heatCapacityAt kB (Real.log 2) := by
  have hvar := twoLevel_variance
  have hT : 0 < temperature kB (Real.log 2) := by
    unfold temperature
    exact div_pos one_pos (mul_pos hk (Real.log_pos (by norm_num)))
  unfold Ensemble.heatCapacityAt
  rw [hvar]
  exact div_pos (by norm_num) (mul_pos hk (sq_pos_of_pos hT))

/-- Instance of the main temperature-derivative theorem at the two-level
    system. -/
theorem twoLevel_heatCapacity_deriv (kB : ℝ) (hk : 0 < kB) :
    HasDerivAt
      (fun T => (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).meanEnergyOfTemperature kB T)
      ((twoLevel (Real.log 2) (Real.log_pos (by norm_num))).heatCapacityAt kB (Real.log 2))
      (temperature kB (Real.log 2)) :=
  (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).hasDerivAt_meanEnergy_temperature kB hk

/-- Instance of the Gibbs-entropy identity at the two-level system. -/
theorem twoLevel_entropy_instance (kB : ℝ) :
    (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).thermoEntropyAt kB (Real.log 2) =
      -kB * ∑ i : Bool,
        (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).probAt (Real.log 2) i *
          Real.log ((twoLevel (Real.log 2) (Real.log_pos (by norm_num))).probAt (Real.log 2) i) :=
  (twoLevel (Real.log 2) (Real.log_pos (by norm_num))).thermoEntropy_eq_neg_sum kB (Real.log 2)

/-! ## Three-level system and strict entropy maximum -/

/-- Energies `0, 1, 2` on the three microstates of `Fin 3`. -/
noncomputable abbrev threeLevel (β : ℝ) (hβ : 0 < β) : Ensemble (Fin 3) :=
  { energy := fun i => ((i : ℕ) : ℝ), beta := β, beta_pos := hβ, nonempty := ⟨0⟩ }

/-- The non-canonical comparison vector `q = (5/7, 0, 2/7)`: normalized
    and with mean energy `4/7`, but not equal to the canonical
    `p = (4/7, 2/7, 1/7)`. -/
noncomputable def q3 : Fin 3 → ℝ :=
  fun i => if i = 0 then 5 / 7 else if i = 1 then 0 else 2 / 7

theorem threeLevel_partition :
    (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).partitionAt (Real.log 2) = 7 / 4 := by
  unfold Ensemble.partitionAt
  simp [Fin.sum_univ_three, exp_neg_log_two, exp_neg_two_log_two]
  norm_num

theorem threeLevel_mean :
    (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).meanEnergyAt (Real.log 2) = 4 / 7 := by
  have hZ := threeLevel_partition
  unfold Ensemble.meanEnergyAt Ensemble.probAt
  simp [Fin.sum_univ_three, hZ, exp_neg_log_two, exp_neg_two_log_two]
  norm_num

theorem q3_zero : q3 0 = 5 / 7 := by norm_num [q3]

theorem q3_one : q3 1 = 0 := by norm_num [q3]

theorem q3_two : q3 2 = 2 / 7 := by norm_num [q3]

theorem q3_nonneg : ∀ i, 0 ≤ q3 i := by
  intro i
  fin_cases i <;> norm_num [q3]

theorem sum_q3 : ∑ i : Fin 3, q3 i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [q3]

theorem mean_q3 : ∑ i : Fin 3, q3 i * ((i : ℕ) : ℝ) = 4 / 7 := by
  rw [Fin.sum_univ_three]
  norm_num [q3]

theorem hm_q3 :
    ∑ i : Fin 3, q3 i * (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).energy i =
      (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).meanEnergyAt (Real.log 2) := by
  have h1 : ∑ i : Fin 3, q3 i *
      (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).energy i = 4 / 7 := by
    change ∑ i : Fin 3, q3 i * ((i : ℕ) : ℝ) = 4 / 7
    rw [mean_q3]
  rw [h1, threeLevel_mean]

theorem probAt_one :
    (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).probAt (Real.log 2) 1 = 2 / 7 := by
  have hZ := threeLevel_partition
  unfold Ensemble.probAt
  simp [hZ, exp_neg_log_two]
  norm_num

theorem q3_ne_probAt :
    q3 ≠ (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).probAt (Real.log 2) := by
  intro h
  have h1 := congrFun h 1
  rw [q3_one, probAt_one] at h1
  norm_num at h1

/-- The strict form of the maximum-entropy theorem at a concrete
    non-canonical but admissible `q`: the canonical entropy is strictly
    larger. -/
theorem threeLevel_strictMax :
    gibbsEntropyOf q3 <
      (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).gibbsEntropy (Real.log 2) := by
  have hle := (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).gibbsEntropy_le_canonical
    (Real.log 2) q3_nonneg sum_q3 hm_q3
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have heq : q3 = (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).probAt (Real.log 2) :=
      (threeLevel (Real.log 2) (Real.log_pos (by norm_num))).eq_probAt_of_gibbsEntropy_eq
        (Real.log 2) q3_nonneg sum_q3 hm_q3 h
    exact q3_ne_probAt heq

end Examples

end CANON

/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Statements module: the card-level results on a finite canonical ensemble.

  Theory Card (statement_en): For equilibrium states with energies `E_i`
  and `β = (k_B T)⁻¹`, define `Z(β) = ∑_i exp(-β E_i)` and
  `p_i = exp(-β E_i)/Z`.  Then
  `F = -k_B T ln Z`,
  `U = ⟨E⟩ = -∂_β ln Z`,
  `S = k_B(ln Z + β U) = -k_B ∑_i p_i ln p_i`, and
  `C_V = (∂U/∂T)_{V,N} = Var(E)/(k_B T²) ≥ 0`.
  The canonical probabilities uniquely maximize Gibbs entropy subject to
  normalization and `∑_i p_i E_i = U`.

  The statements below are the formal counterparts:

  * `freeEnergy_eq` — `F = -k_B T ln Z` at `T = 1/(k_B β)`;
  * `meanEnergy_eq_neg_deriv_logPartition` — `U = -∂_β ln Z`;
  * `entropy_eq_thermo` — `S = k_B(ln Z + β U)`;
  * `entropy_eq_gibbs` — `S = -k_B ∑_i p_i ln p_i`;
  * `heatCapacity_deriv` — `(∂U/∂T)_{V,N} = C_V` as a derivative at
    `T = 1/(k_B β)`, with the energy levels fixed;
  * `heatCapacity_eq_variance` — `C_V = Var(E)/(k_B T²)`;
  * `heatCapacity_nonneg` — `C_V ≥ 0`;
  * `canonical_maxEntropy` — the unique maximum-Gibbs-entropy
    characterization;
  * `canonical_response_identities` — the four response identities
    bundled, matching the card's conjunction.

  All results are conditional only on `β > 0`, `k_B > 0` (where the card
  uses a temperature), and the finite nonempty index type.  The card's
  "fixed energy levels when differentiating" is built in: every derivative
  is taken with the energy function `C.energy` held fixed.  The card's
  convergence qualifier is vacuous for finite `ι`, and there is no phase
  boundary in the finite model (`Z` is a finite sum of exponentials and is
  smooth and positive for all `β`).
-/

set_option maxHeartbeats 800000

namespace CANON

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Helmholtz free energy: `F = -k_B T ln Z` with `T = 1/(k_B β)`. -/
theorem freeEnergy_eq (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.freeEnergyAt C.beta =
      -kB * temperature kB C.beta * Real.log (C.partitionAt C.beta) :=
  C.freeEnergyAt_eq kB C.beta (ne_of_gt hk) (ne_of_gt C.beta_pos)

/-- `U = ⟨E⟩ = -∂_β ln Z`. -/
theorem meanEnergy_eq_neg_deriv_logPartition (C : Ensemble ι) :
    deriv (fun b => Real.log (C.partitionAt b)) C.beta =
      -(C.meanEnergyAt C.beta) :=
  (C.hasDerivAt_logPartitionAt C.beta).deriv

/-- `S = k_B(ln Z + β U)`. -/
theorem entropy_eq_thermo (C : Ensemble ι) (kB : ℝ) :
    C.thermoEntropyAt kB C.beta =
      kB * (Real.log (C.partitionAt C.beta) +
        C.beta * C.meanEnergyAt C.beta) := rfl

/-- `S = -k_B ∑_i p_i ln p_i`, so the thermodynamic entropy is exactly
    the Gibbs entropy of the canonical distribution. -/
theorem entropy_eq_gibbs (C : Ensemble ι) (kB : ℝ) :
    C.thermoEntropyAt kB C.beta =
      -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) :=
  C.thermoEntropy_eq_neg_sum kB C.beta

/-- The card's two entropy forms together:
    `S = k_B(ln Z + β U) = -k_B ∑_i p_i ln p_i`. -/
theorem entropy_identities (C : Ensemble ι) (kB : ℝ) :
    C.thermoEntropyAt kB C.beta =
        kB * (Real.log (C.partitionAt C.beta) +
          C.beta * C.meanEnergyAt C.beta) ∧
      C.thermoEntropyAt kB C.beta =
        -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) :=
  ⟨entropy_eq_thermo C kB, entropy_eq_gibbs C kB⟩

/-- `(∂U/∂T)_{V,N} = C_V`: differentiating the mean energy with respect to
    temperature at fixed energy levels gives the heat capacity. -/
theorem heatCapacity_deriv (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    HasDerivAt (fun T => C.meanEnergyOfTemperature kB T)
      (C.heatCapacityAt kB C.beta) (temperature kB C.beta) :=
  C.hasDerivAt_meanEnergy_temperature kB hk

/-- `C_V = Var(E)/(k_B T²)`: the heat capacity is the energy variance
    divided by `k_B T²`. -/
theorem heatCapacity_eq_variance (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.heatCapacityAt kB C.beta =
      C.varianceAt C.beta / (kB * (temperature kB C.beta) ^ 2) := rfl

/-- β-form of the fluctuation identity: `C_V = k_B β² Var(E)`. -/
theorem heatCapacity_eq_beta_form (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.heatCapacityAt kB C.beta = kB * C.beta ^ 2 * C.varianceAt C.beta :=
  C.heatCapacityAt_eq kB C.beta (ne_of_gt hk) (ne_of_gt C.beta_pos)

/-- `C_V ≥ 0`: the heat capacity is an exact nonnegative energy
    fluctuation. -/
theorem heatCapacity_nonneg (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    0 ≤ C.heatCapacityAt kB C.beta :=
  C.heatCapacityAt_nonneg kB C.beta hk C.beta_pos

/-- The canonical distribution is admissible for the maximum-entropy
    problem: normalized and of mean energy `U`. -/
theorem canonical_admissible (C : Ensemble ι) :
    (∀ i, 0 ≤ C.probAt C.beta i) ∧
      (∑ i : ι, C.probAt C.beta i = 1) ∧
      (∑ i : ι, C.probAt C.beta i * C.energy i = C.meanEnergyAt C.beta) :=
  C.canonical_admissible

/-- The canonical probabilities uniquely maximize the Gibbs entropy
    subject to `∑ q_i = 1` and `∑ q_i E_i = U`. -/
theorem canonical_maxEntropy (C : Ensemble ι) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt C.beta) :
    gibbsEntropyOf q ≤ C.gibbsEntropy C.beta ∧
      (gibbsEntropyOf q = C.gibbsEntropy C.beta ↔ q = C.probAt C.beta) :=
  C.canonical_maximizes_gibbsEntropy hq0 hq1 hm

/-- The card's four response identities and the nonnegative heat-capacity
    fluctuation bundled into one theorem. -/
theorem canonical_response_identities (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.freeEnergyAt C.beta =
        -kB * temperature kB C.beta * Real.log (C.partitionAt C.beta) ∧
      deriv (fun b => Real.log (C.partitionAt b)) C.beta =
        -(C.meanEnergyAt C.beta) ∧
      C.thermoEntropyAt kB C.beta =
        -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) ∧
      HasDerivAt (fun T => C.meanEnergyOfTemperature kB T)
        (C.heatCapacityAt kB C.beta) (temperature kB C.beta) ∧
      0 ≤ C.heatCapacityAt kB C.beta :=
  ⟨freeEnergy_eq C kB hk, meanEnergy_eq_neg_deriv_logPartition C,
    entropy_eq_gibbs C kB, heatCapacity_deriv C kB hk,
    heatCapacity_nonneg C kB hk⟩

end CANON
