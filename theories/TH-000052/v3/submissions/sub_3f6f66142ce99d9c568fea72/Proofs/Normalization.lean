import Definitions
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory
open scoped ComplexConjugate
namespace SD

theorem wave_unit_norm {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (χ : Fin N → X → ℂ)
    (hI : ∀ i j, Integrable (fun x => conj (χ i x) * χ j x) μ)
    (hO : ∀ i j, (∫ x, conj (χ i x) * χ j x ∂μ) = if i = j then 1 else 0) :
    (∫ x, conj (wave χ x) * wave χ x ∂Measure.pi (fun _ : Fin N => μ)) = 1 := by
  classical
  let ν := Measure.pi (fun _ : Fin N => μ)
  let S := Equiv.Perm (Fin N)
  let s (p : S) : ℂ := ((Equiv.Perm.sign p : ℤ) : ℂ)
  let t (p : S) (x : Fin N → X) := s p * ∏ i, χ (p i) (x i)
  let c : ℂ := ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ)
  have hw (x : Fin N → X) : wave χ x = c * ∑ p : S, t p x := by
    change c * (Matrix.of (fun i j => χ j (x i))).det = _
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have ht (p q : S) (x : Fin N → X) :
      conj (t p x) * t q x = (s p * s q) * ∏ i, (conj (χ (p i) (x i)) * χ (q i) (x i)) := by
    simp only [t, map_mul, map_prod, s, map_intCast, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  have hti (p q : S) : Integrable (fun x => conj (t p x) * t q x) ν := by
    simp_rw [ht]
    exact (Integrable.fintype_prod (fun i => hI (p i) (q i))).const_mul _
  have hto (p q : S) : (∫ x, conj (t p x) * t q x ∂ν) = if p = q then 1 else 0 := by
    simp_rw [ht]
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun i x => conj (χ (p i) x) * χ (q i) x)]
    simp_rw [hO]
    by_cases h : p = q
    · subst q
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hh | hh <;> simp [s, hh]
    · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
        by_contra! hn
        exact h (Equiv.ext hn)
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  have hexp (x : Fin N → X) : conj (wave χ x) * wave χ x =
      (conj c * c) * ∑ p : S, ∑ q : S, conj (t p x) * t q x := by
    rw [hw, map_mul, map_sum]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ac_rfl
  simp_rw [hexp]
  change (∫ x, (conj c * c) * ∑ p : S, ∑ q : S, conj (t p x) * t q x ∂ν) = _
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hti p q))]
  simp_rw [integral_finsetSum _ (fun q _ => hti _ q), hto]
  simp [S, Fintype.card_perm, c]
  rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N)
end SD
