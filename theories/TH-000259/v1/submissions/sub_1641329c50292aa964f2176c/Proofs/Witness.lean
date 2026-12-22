import Proofs.Main

/-!
# A concrete normalized antisymmetric two-electron witness (TH-000259)

Take `X = Fin 4` with counting measure `μ`, so the two-electron space is the finite type
`Fin 2 → Fin 4`.  The wavefunction `witnessPsi` is supported on
`(0,1), (1,0), (2,3), (3,2)` with values `±1/2`; it is normalized and antisymmetric.
Applying the main theorem gives a double pair-density integral of `2 = 2·1`, which shows
that the normalization theorem is non-vacuous and that the pair density is not identically
zero.

取 `X = Fin 4` 与计数测度 `μ`，两电子空间为有限类型 `Fin 2 → Fin 4`。波函数
`witnessPsi` 支撑在 `(0,1), (1,0), (2,3), (3,2)` 上，取值为 `±1/2`；它归一且反对称。
代入主定理得到电子对密度的二重积分为 `2 = 2·1`，表明归一化定理非空，且电子对密度
不恒为零。
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- Product of counting measures over a finite index equals counting measure. -/
lemma pi_count {ι α : Type*} [Fintype ι] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    Measure.pi (fun _ : ι => (Measure.count : Measure α)) = Measure.count := by
  classical
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.count_apply (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  rw [Set.encard_pi_eq_prod_encard]
  have hcount : ∀ i, Measure.count (s i) = ENat.toENNReal ((s i).encard) :=
    fun i => Measure.count_apply (hs i)
  simp_rw [hcount]
  change ENat.toENNRealRingHom (∏ i, (s i).encard) =
    ∏ i, ENat.toENNRealRingHom ((s i).encard)
  exact map_prod ENat.toENNRealRingHom _ Finset.univ

/-- The nonnegative integral against the product counting measure is a finite sum. -/
lemma lintegral_pi_count {ι α : Type*} [Fintype ι] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (f : (ι → α) → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : ι => (Measure.count : Measure α)) = ∑' x, f x := by
  rw [pi_count, lintegral_count]

/-- The concrete two-electron wavefunction on `Fin 4` used as a witness. -/
def witnessPsi : (Fin 2 → Fin 4) → ℂ := fun x =>
  if x 0 = 0 ∧ x 1 = 1 then (1 / 2 : ℂ)
  else if x 0 = 1 ∧ x 1 = 0 then (-1 / 2 : ℂ)
  else if x 0 = 2 ∧ x 1 = 3 then (1 / 2 : ℂ)
  else if x 0 = 3 ∧ x 1 = 2 then (-1 / 2 : ℂ)
  else 0

lemma witnessPsi_measurable : Measurable witnessPsi := measurable_of_finite witnessPsi

lemma witnessPsi_antisymmetric : IsAntisymmetric witnessPsi := by
  intro i j x hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals
    generalize hx0 : x 0 = a
    generalize hx1 : x 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [witnessPsi, Equiv.swap_apply_left, Equiv.swap_apply_right, hx0, hx1] <;>
      norm_num

lemma witnessPsi_real_integral_eq_one :
    ∫ x : Fin 2 → Fin 4, ‖witnessPsi x‖ ^ 2
      ∂(Measure.count : Measure (Fin 2 → Fin 4)) = 1 := by
  rw [integral_count]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 4))
    (fun x : Fin 2 → Fin 4 => ‖witnessPsi x‖ ^ 2)
    (fun p : Fin 4 × Fin 4 =>
      ‖witnessPsi ((finTwoArrowEquiv (Fin 4)).symm p)‖ ^ 2)]
  · rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ, witnessPsi]
    norm_num
  · intro x
    simp only [Equiv.symm_apply_apply]

lemma witnessPsi_normalized :
    IsNormalized (Measure.count : Measure (Fin 4)) witnessPsi := by
  unfold IsNormalized
  rw [pi_count]
  have hInt : Integrable (fun x : Fin 2 → Fin 4 => ‖witnessPsi x‖ ^ 2) Measure.count :=
    Integrable.of_finite
  have hnonneg : 0 ≤ᵐ[Measure.count] (fun x : Fin 2 → Fin 4 => ‖witnessPsi x‖ ^ 2) :=
    ae_of_all _ fun x => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  rw [witnessPsi_real_integral_eq_one]
  simp

/-- The concrete witness satisfies the main theorem with value `2 = 2·1`. -/
theorem witnessPsi_pairDensity_integral :
    ∫ r1, ∫ r2, pairDensity (Measure.count : Measure (Fin 4)) 0 witnessPsi r1 r2
        ∂(Measure.count : Measure (Fin 4)) ∂(Measure.count : Measure (Fin 4)) = 2 := by
  rw [pairDensity_integral_eq_main (Measure.count : Measure (Fin 4)) 0 witnessPsi
    witnessPsi_antisymmetric witnessPsi_measurable witnessPsi_normalized]
  norm_num [orderedPairCount]

/-- The witness pair density is not identically zero. -/
theorem witnessPsi_pairDensity_integral_ne_zero :
    (∫ r1, ∫ r2, pairDensity (Measure.count : Measure (Fin 4)) 0 witnessPsi r1 r2
        ∂(Measure.count : Measure (Fin 4)) ∂(Measure.count : Measure (Fin 4))) ≠ 0 := by
  rw [witnessPsi_pairDensity_integral]
  norm_num

end PDEN2
