import Statements
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and nontriviality checks (TH-000258, DEN1)

This module supplies a finite configuration-space instance showing that the
hypotheses of the main theorem are satisfiable and that the conclusion is
non-vacuous.  The one-particle space is `X = Fin 4` with the counting measure,
there are `N = 2` electrons (`n = 1` remaining coordinate), and the wavefunction
`witnessPsi` is the normalized, exchange-antisymmetric function with nonzero
components

`(0,1) : 1/2`, `(1,0) : -1/2`, `(2,3) : 1/2`, `(3,2) : -1/2`.

Its electron density equals `1/2` at every position, integrates to `2` (the
electron number), and is not identically zero.

中文摘要：本模块在有限配置空间 `X = Fin 4`（计数测度）与 `N = 2` 电子上给出
归一化、交换反对称的见证波函数 `witnessPsi`；其电子密度在四个位置上均为
`1/2`，积分为 2（电子数），且不恒为零，从而表明主定理的假设可满足、结论
非平凡。
-/

namespace DEN1

open MeasureTheory
open scoped ComplexOrder ComplexConjugate

noncomputable section

/-- A normalized, exchange-antisymmetric two-electron wavefunction on four
discrete positions.  Nonzero components: `(0,1) ↦ 1/2`, `(1,0) ↦ -1/2`,
`(2,3) ↦ 1/2`, `(3,2) ↦ -1/2`. -/
noncomputable def witnessPsi (r : Fin 2 → Fin 4) : ℂ :=
  if r 0 = 0 ∧ r 1 = 1 then (1 : ℂ) / 2
  else if r 0 = 1 ∧ r 1 = 0 then -((1 : ℂ) / 2)
  else if r 0 = 2 ∧ r 1 = 3 then (1 : ℂ) / 2
  else if r 0 = 3 ∧ r 1 = 2 then -((1 : ℂ) / 2)
  else 0

/-- The witness is integrable for the product counting measure. -/
theorem witnessPsi_integrable :
    Integrable (fun r : Fin 2 → Fin 4 => Complex.normSq (witnessPsi r))
      (Measure.pi (fun _ : Fin 2 => (Measure.count : Measure (Fin 4)))) := by
  apply Integrable.of_finite

/-- The product counting measure of a singleton is `1`. -/
lemma witness_product_count_singleton (x : Fin 2 → Fin 4) :
    (Measure.pi (fun _ : Fin 2 => (Measure.count : Measure (Fin 4)))).real {x} = 1 := by
  rw [measureReal_def, Measure.pi_singleton]
  simp

/-- The witness is L²-normalized. -/
theorem witnessPsi_normalized :
    (∫ r : Fin 2 → Fin 4, Complex.normSq (witnessPsi r)
      ∂(Measure.pi (fun _ : Fin 2 => (Measure.count : Measure (Fin 4))))) = 1 := by
  rw [integral_fintype witnessPsi_integrable]
  simp only [witness_product_count_singleton, one_smul]
  let e := (MeasurableEquiv.finTwoArrow (α := Fin 4)).toEquiv
  have hsum : (∑ x : Fin 2 → Fin 4, Complex.normSq (witnessPsi x))
      = ∑ p : Fin 4 × Fin 4, Complex.normSq (witnessPsi (e.symm p)) := by
    simpa using (Equiv.sum_comp e
      (fun p : Fin 4 × Fin 4 => Complex.normSq (witnessPsi (e.symm p))))
  rw [hsum]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [e, witnessPsi]
  norm_num

/-- The witness is antisymmetric under exchange of the two electron
coordinates. -/
theorem witnessPsi_antisymmetric : IsAntisymmetric witnessPsi := by
  intro i j hij r
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals
    simp only [witnessPsi]
    generalize hr0 : r 0 = a
    generalize hr1 : r 1 = b
    fin_cases a <;> fin_cases b <;> simp [hr0, hr1]

/-- The product counting measure on `Fin 1 → Fin 4` of a singleton is `1`. -/
lemma witness_one_coord_count_singleton (y : Fin 1 → Fin 4) :
    (Measure.pi (fun _ : Fin 1 => (Measure.count : Measure (Fin 4)))).real {y} = 1 := by
  rw [measureReal_def, Measure.pi_singleton]
  simp

/-- The witness electron density equals `1/2` at every position. -/
theorem witnessPsi_density_eq (x : Fin 4) :
    density (Measure.count : Measure (Fin 4)) 1 witnessPsi x = 1 / 2 := by
  unfold density
  rw [integral_fintype (Integrable.of_finite
    (μ := (Measure.pi (fun _ : Fin 1 => (Measure.count : Measure (Fin 4))))))]
  simp only [witness_one_coord_count_singleton, one_smul]
  let e := Equiv.funUnique (Fin 1) (Fin 4)
  have hsum : (∑ y : Fin 1 → Fin 4,
        Complex.normSq (witnessPsi (Fin.cons x y)))
      = ∑ a : Fin 4, Complex.normSq (witnessPsi (Fin.cons x (fun _ => a))) :=
    (Equiv.sum_comp e.symm
      (fun y : Fin 1 → Fin 4 => Complex.normSq (witnessPsi (Fin.cons x y)))).symm
  rw [hsum]
  fin_cases x <;> simp [witnessPsi, Fin.sum_univ_four]

/-- The witness density at position `0` is `1/2`. -/
theorem witnessPsi_density_zero :
    density (Measure.count : Measure (Fin 4)) 1 witnessPsi 0 = 1 / 2 :=
  witnessPsi_density_eq 0

/-- The witness density is not identically zero. -/
theorem witnessPsi_density_nonzero :
    density (Measure.count : Measure (Fin 4)) 1 witnessPsi 0 ≠ 0 := by
  rw [witnessPsi_density_zero]
  norm_num

/-- Concrete instance of the main trace-normalization theorem:
the witness density integrates to the electron number `2`. -/
theorem witnessPsi_density_trace :
    (∫ x : Fin 4, density (Measure.count : Measure (Fin 4)) 1 witnessPsi x
      ∂(Measure.count : Measure (Fin 4))) = (2 : ℝ) := by
  have h := density_integral_eq_electrons_of_physical
    (μ := (Measure.count : Measure (Fin 4))) (n := 1) witnessPsi
    witnessPsi_antisymmetric witnessPsi_integrable witnessPsi_normalized
  simpa using h

end

end DEN1
