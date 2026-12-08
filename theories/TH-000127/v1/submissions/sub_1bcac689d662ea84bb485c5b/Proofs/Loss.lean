import Definitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators

namespace CRN
open Set

theorem loss_bound (x d : ℝ → ℝ) (T L : ℝ) (hT : 0 ≤ T) (h0 : 0 < x 0)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt x (d s) (Icc 0 T) s)
    (loss : ∀ s ∈ Icc 0 T, -(L * x s) ≤ d s) :
    x 0 * Real.exp (-(L*T)) ≤ x T ∧ 0 < x T := by
  let f := fun s => Real.exp (L*s) * x s
  have df (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt f (Real.exp (L*s) * (L*x s + d s)) (Icc 0 T) s := by
    have hlin : HasDerivAt (fun u : ℝ => L*u) L s := by
      simpa using (hasDerivAt_id s).const_mul L
    convert hlin.exp.hasDerivWithinAt.mul (hd s hs) using 1
    ring
  have mono : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (df s hs).continuousWithinAt)
      (fun s hs => (df s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    exact mul_nonneg (Real.exp_pos _).le (by linarith [loss s (interior_subset hs)])
  have inc := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have lower : x 0 * Real.exp (-(L*T)) ≤ x T := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    simpa [f, mul_comm] using inc
  exact ⟨lower, (mul_pos h0 (Real.exp_pos _)).trans_le lower⟩

theorem conversion_example :
    let N : Bool → Unit → ℤ := fun i _ => if i then 1 else -1
    let v : (Bool → ℝ) → Unit → ℝ := fun c _ => c false
    let c : ℝ → Bool → ℝ := fun t i => if i then 2 - Real.exp (-t) else Real.exp (-t)
    (∀ t i, HasDerivAt (fun s => c s i) (field N v (c t) i) t) ∧
    (∀ t, pool (fun _ => 1) (c t) = 2) ∧
    (∀ t, 0 ≤ t → ∀ i, 0 < c t i) ∧ field N v (c 0) false ≠ 0 := by
  intro N v c
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i
    cases i
    · simpa [field,column,N,v,c] using ha t
    · simpa [field,column,N,v,c] using HasDerivAt.const_sub 2 (ha t)
  · intro t
    simp [pool,c]
  · intro t ht i
    cases i
    · exact Real.exp_pos _
    · change 0 < 2 - Real.exp (-t)
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  · norm_num [field,column,N,v,c]

end CRN
