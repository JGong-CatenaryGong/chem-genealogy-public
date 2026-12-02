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
import Definitions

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
