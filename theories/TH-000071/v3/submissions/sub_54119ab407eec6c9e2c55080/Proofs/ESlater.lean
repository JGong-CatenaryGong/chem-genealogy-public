import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate BigOperators

namespace EDEN

noncomputable def signedMinor {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) : ℂ :=
  (-1) ^ i.val * (A.submatrix Fin.succ i.succAbove).det

theorem slater_laplace {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    A.det = ∑ i, A 0 i * signedMinor A i := by
  rw [Matrix.det_succ_row_zero]
  exact Finset.sum_congr rfl fun i _ => by unfold signedMinor; ring

private theorem integral_normSq_sum {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Y] (μ : Measure Y) (a : ι → ℂ) (c : ι → Y → ℂ) (k : ℝ)
    (hint : ∀ i j, Integrable (fun y => conj (c i y) * c j y) μ)
    (hgram : ∀ i j, (∫ y, conj (c i y) * c j y ∂μ) = if i = j then (k : ℂ) else 0) :
    (∫ y, Complex.normSq (∑ i, a i * c i y) ∂μ) = k * ∑ i, Complex.normSq (a i) := by
  let term (i j : ι) (y : Y) := (conj (a i) * a j) * (conj (c i y) * c j y)
  have ht (i j : ι) : Integrable (term i j) μ := (hint i j).const_mul _
  have hex (y : Y) : (Complex.normSq (∑ i, a i * c i y) : ℂ) = ∑ i, ∑ j, term i j y := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold term; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  simp_rw [integral_finsetSum _ (fun j _ => ht _ j)]
  simp only [term, integral_const_mul, hgram, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Complex.normSq_eq_conj_mul_self]
  push_cast
  ring

theorem slater_occupied_density {n : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (A : Y → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (a : Fin (n+1) → ℂ)
    (hrow : ∀ y i, A y 0 i = a i)
    (hint : ∀ i j, Integrable (fun y => conj (signedMinor (A y) i) * signedMinor (A y) j) μ)
    (hgram : ∀ i j, (∫ y, conj (signedMinor (A y) i) * signedMinor (A y) j ∂μ) =
      if i = j then (n.factorial : ℂ) else 0) :
    ((n + 1 : ℕ) : ℝ) * (∫ y, Complex.normSq (A y).det ∂μ) / (n+1).factorial =
      ∑ i, Complex.normSq (a i) := by
  simp_rw [slater_laplace, hrow]
  rw [integral_normSq_sum μ a (fun i y => signedMinor (A y) i) n.factorial hint (by simpa using hgram)]
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hF : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp


theorem slater_spin_sum {n : ℕ} {S : Type*} [Fintype S] (a : S → Fin (n+1) → ℂ)
    (ρ : S → ℝ) (h : ∀ s, ρ s = ∑ i, Complex.normSq (a s i)) :
    ∑ s, ρ s = ∑ i, ∑ s, Complex.normSq (a s i) := by
  simp_rw [h]
  exact Finset.sum_comm

theorem slater_two_orbitals {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (u v : Y → ℂ) (a b : ℂ)
    (hint : ∀ i j : Fin 2, Integrable (fun y => conj (![u y, v y] i) * ![u y, v y] j) μ)
    (hov : ∀ i j : Fin 2, (∫ y, conj (![u y, v y] i) * ![u y, v y] j ∂μ) =
      if i = j then 1 else 0) :
    (∫ y, Complex.normSq (a * v y - b * u y) ∂μ) = Complex.normSq a + Complex.normSq b := by
  let coeff : Fin 2 → ℂ := ![-b, a]
  have h := integral_normSq_sum μ coeff (fun i y => ![u y, v y] i) 1 hint (by simpa using hov)
  simpa [coeff, Fin.sum_univ_two, sub_eq_add_neg, add_comm, mul_comm] using h

end EDEN

