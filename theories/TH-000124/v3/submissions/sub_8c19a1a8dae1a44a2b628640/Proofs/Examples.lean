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
import Proofs.Entropy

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
