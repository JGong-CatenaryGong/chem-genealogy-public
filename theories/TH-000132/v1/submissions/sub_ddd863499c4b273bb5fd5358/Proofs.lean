import Statements
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace GCEL

open ChemLean.Kernel
open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

/-! ## A concrete two-point configuration space -/

/-- Two-point probability measure on `Bool`, used to exhibit a non-vacuous chain model. -/
noncomputable def twoPoint : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

lemma ennreal_half_mul_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel (by simp) (by simp)

instance instIsProbabilityMeasure_twoPoint : IsProbabilityMeasure twoPoint := by
  constructor
  simp only [twoPoint, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _)]
  norm_num
  exact ennreal_half_mul_two

lemma integrable_dirac_bool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Bool → E) (a : Bool) : Integrable f (Measure.dirac a) := by
  refine integrable_dirac ?_
  simp

/-- Expectation with respect to `twoPoint` is the arithmetic mean of the two values. -/
theorem integral_twoPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Bool → E) :
    ∫ c, f c ∂twoPoint = (1 / 2 : ℝ) • (f true + f false) := by
  unfold twoPoint
  rw [MeasureTheory.integral_smul_measure f (1 / 2 : ℝ≥0∞)]
  rw [MeasureTheory.integral_add_measure (integrable_dirac_bool f true)
        (integrable_dirac_bool f false)]
  rw [MeasureTheory.integral_dirac f true, MeasureTheory.integral_dirac f false]
  have h : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [h]

/-! ## The standard orthonormal basis of `Vec3` -/

/-- Standard basis vector `e_j` of `ℝ³`. -/
noncomputable def stdBasis (j : Fin 3) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = j then (1 : ℝ) else 0)

/-- The standard basis vectors are orthonormal. -/
theorem stdBasis_inner (j k : Fin 3) : ⟪stdBasis j, stdBasis k⟫ = if j = k then 1 else 0 := by
  simp only [stdBasis, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, star_trivial,
    Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> simp

/-! ## A non-vacuous ideal chain -/

/-- Segment vectors of the example chain: antiparallel standard basis vectors on the two
    configurations. -/
noncomputable def exampleSeg (j : Fin 3) (c : Bool) : Vec3 :=
  if c then stdBasis j else -stdBasis j

/-- A concrete three-segment ideal chain with unit segment length, built on the two-point
    configuration space with antiparallel segment orientations.  This instance witnesses that
    `IdealChain` is inhabited, so the main theorems are not vacuous. -/
noncomputable def exampleChain : IdealChain Bool where
  N := 3
  b := 1
  b_pos := by norm_num
  measure := twoPoint
  isProbability := inferInstance
  seg := exampleSeg
  seg_integrable := fun _ => Integrable.of_finite
  seg_mean_zero := fun j => by
    rw [integral_twoPoint (exampleSeg j)]
    simp [exampleSeg]
  seg_inner_integrable := fun _ _ => Integrable.of_finite
  seg_inner := fun j k => by
    rw [integral_twoPoint (fun c : Bool => ⟪exampleSeg j c, exampleSeg k c⟫)]
    simp [exampleSeg, stdBasis_inner, smul_eq_mul]
    split_ifs <;> norm_num

/-- The example chain is a genuine instance of the model: `IdealChain Bool` is inhabited. -/
theorem exampleChain_nonvacuous : Nonempty (IdealChain Bool) := ⟨exampleChain⟩

/-- The example chain satisfies the exact second-moment identity with `N = 3`, `b = 1`. -/
theorem exampleChain_second_moment :
    ∫ c, ‖exampleChain.endToEnd c‖ ^ 2 ∂twoPoint = 3 := by
  have h := mean_sq_endToEnd exampleChain
  simpa [exampleChain] using h

/-! ## A non-vacuous Gaussian regime -/

/-- Unit physical constants, used only to instantiate the Gaussian regime. -/
noncomputable def unitConstants : PhysicalConstants := {
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num
}

/-- Gaussian regime with `N = 2`, `b = 1`, `T = 300` and unit Boltzmann constant. -/
noncomputable def exampleRegime : GaussianRegime := {
  constants := unitConstants
  N := 2
  N_pos := by norm_num
  b := 1
  b_pos := by norm_num
  T := 300
  T_pos := by norm_num
}

/-- The Gaussian regime is inhabited. -/
theorem exampleRegime_nonvacuous : Nonempty GaussianRegime := ⟨exampleRegime⟩

/-- Numeric check of the entropic spring constant: `3 k_B T / (N b²) = 450`. -/
theorem exampleRegime_springConstant : exampleRegime.entropicSpringConstant = 450 := by
  unfold GaussianRegime.entropicSpringConstant
  norm_num [exampleRegime, unitConstants]

/-- Numeric check of the Hookean force law: the restoring force at `e₀` is `-450 e₀`. -/
theorem exampleRegime_restoringForce :
    exampleRegime.restoringForce (stdBasis 0) = (-450 : ℝ) • stdBasis 0 := by
  unfold GaussianRegime.restoringForce
  rw [exampleRegime_springConstant]
  simp only [neg_smul]

end GCEL
