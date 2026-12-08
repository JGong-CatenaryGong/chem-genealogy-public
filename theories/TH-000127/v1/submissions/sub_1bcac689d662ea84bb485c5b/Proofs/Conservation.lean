import Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace CRN

theorem left_null_field {I R : Type*} [Fintype I] [Fintype R]
    (N : I → R → ℤ) (v : (I → ℝ) → R → ℝ) (y x : I → ℝ)
    (hy : ∀ j, ∑ i, y i * (N i j : ℝ) = 0) : pool y (field N v x) = 0 := by
  unfold pool field
  simp only [column]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hy, zero_mul, Finset.sum_const_zero]

theorem conservation {I R : Type*} [Fintype I] [Fintype R]
    (N : I → R → ℤ) (v : (I → ℝ) → R → ℝ) (y : I → ℝ) (c : ℝ → I → ℝ)
    (s : Set ℝ) (hs : Convex ℝ s) (h0 : 0 ∈ s)
    (hy : ∀ j, ∑ i, y i * (N i j : ℝ) = 0)
    (ode : ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun u => c u i) (field N v (c t) i) s t) :
    (∀ t ∈ s, HasDerivWithinAt (fun u => pool y (c u)) 0 s t) ∧
      ∀ t ∈ s, pool y (c t) = pool y (c 0) := by
  have hd t (ht : t ∈ s) : HasDerivWithinAt (fun u => pool y (c u)) 0 s t := by
    rw [← left_null_field N v y (c t) hy]
    exact HasDerivWithinAt.fun_sum fun i _ => (ode t ht i).const_mul (y i)
  refine ⟨hd, ?_⟩
  intro t ht
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := (0 : ℝ)) (fun _ _ => by simp) h0 ht
  exact sub_eq_zero.mp (by simpa using h)

theorem boundary {I R : Type*} [Fintype R] (N : I → R → ℤ)
    (v : (I → ℝ) → R → ℝ) (reactant : I → R → Prop)
    (consumed : ∀ i j, N i j < 0 → reactant i j)
    (rate_pos : ∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ v x j)
    (vanish : ∀ x, (∀ i, 0 ≤ x i) → ∀ i j, reactant i j → x i = 0 → v x j = 0)
    (x : I → ℝ) (hx : ∀ j, 0 ≤ x j) (i : I) (hi : x i = 0) : 0 ≤ field N v x i := by
  apply Finset.sum_nonneg
  intro j _
  by_cases h : N i j < 0
  · rw [vanish x hx i j (consumed i j h) hi, mul_zero]
  · exact mul_nonneg (by change (0 : ℝ) ≤ (N i j : ℝ); exact_mod_cast le_of_not_gt h)
      (rate_pos x hx j)

theorem field_locally_lipschitz {I R : Type*} [Fintype I] [Fintype R]
    (N : I → R → ℤ) (v : (I → ℝ) → R → ℝ) (hv : LocallyLipschitz v) :
    LocallyLipschitz (field N v) := by
  let L : (R → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    ∑ j, (N i j : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ℝ) j)
  have h := L.lipschitzWith.locallyLipschitz.comp hv
  convert h using 1
  funext x i
  simp [L, field, column, _root_.sum_apply]

end CRN
