import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Real.Sqrt

namespace CRN
open Set Filter
open scoped Topology

private theorem penalty_slope (x : ℝ) :
    HasDerivAt (fun z : ℝ => (min z 0)^2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [min_eq_left hx.le]
    have h : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with z hz
    simp [min_eq_left hz.le]
  · simp only [min_self, mul_zero]
    have hl : HasDerivWithinAt (fun z : ℝ => (min z 0)^2) 0 (Iic 0) 0 := by
      have h : HasDerivAt (fun z : ℝ => z^2) 0 0 := by simpa using hasDerivAt_pow 2 (0:ℝ)
      exact h.hasDerivWithinAt.congr_of_mem (fun z hz => by rw [min_eq_left hz]) (by simp)
    have hr : HasDerivWithinAt (fun z : ℝ => (min z 0)^2) 0 (Ici 0) 0 := by
      apply (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℝ)).congr_of_mem _ (by simp)
      intro z hz
      simp [min_eq_right (show 0 ≤ z from hz)]
    simpa [Iic_union_Ici] using hl.union hr
  · rw [min_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz
    simp [min_eq_right hz.le]

private theorem penalty_bound {I : Type*} [Fintype I]
    (F : (I → ℝ) → I → ℝ) (x : I → ℝ) (K : NNReal)
    (hb : ∀ y, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ F y i)
    (hl : dist (F x) (F (fun j => max (x j) 0)) ≤ K * dist x (fun j => max (x j) 0)) :
    (∑ i, 2 * min (x i) 0 * F x i) ≤
      ((Fintype.card I : ℝ) * (2 * K)) * ∑ i, (min (x i) 0)^2 := by
  let P := ∑ i, (min (x i) 0)^2
  have hp : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs i : (min (x i) 0)^2 ≤ P :=
    Finset.single_le_sum (f := fun i => (min (x i) 0)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hdist : dist x (fun j => max (x j) 0) ≤ Real.sqrt P := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P)).2
    intro i
    change ‖x i - max (x i) 0‖ ≤ _
    rcases le_total (x i) 0 with h | h
    · simp only [max_eq_right h, sub_zero, Real.norm_eq_abs, abs_of_nonpos h]
      have hi := hs i
      rw [min_eq_left h] at hi
      exact Real.le_sqrt_of_sq_le (by simpa using hi)
    · simp [max_eq_left h, Real.sqrt_nonneg]
  have hcoord i : |F x i - F (fun j => max (x j) 0) i| ≤ K * Real.sqrt P := by
    have hh := norm_le_pi_norm (F x - F (fun j => max (x j) 0)) i
    change |F x i - F (fun j => max (x j) 0) i| ≤ _ at hh
    rw [dist_eq_norm] at hl
    exact hh.trans (hl.trans
      (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
  have hterm i : 2 * min (x i) 0 * F x i ≤ (2 * K) * P := by
    rcases le_total 0 (x i) with h | h
    · rw [min_eq_right h, mul_zero, zero_mul]
      positivity
    · have hface := hb (fun j => max (x j) 0) (fun j => le_max_right _ _) i (max_eq_right h)
      have hdiff := (abs_le.mp (hcoord i)).1
      have hFi : -(K * Real.sqrt P) ≤ F x i := by linarith
      have hmag : -x i ≤ Real.sqrt P := by
        have hi := hs i
        rw [min_eq_left h] at hi
        exact Real.le_sqrt_of_sq_le (by simpa using hi)
      rw [min_eq_left h]
      calc
        2 * x i * F x i ≤ 2 * x i * (-(K * Real.sqrt P)) :=
          mul_le_mul_of_nonpos_left hFi (by linarith)
        _ = ((2 * K) * Real.sqrt P) * (-x i) := by ring
        _ ≤ ((2 * K) * Real.sqrt P) * Real.sqrt P :=
          mul_le_mul_of_nonneg_left hmag (by positivity)
        _ = (2*K)*P := by rw [mul_assoc, Real.mul_self_sqrt hp]
  simpa [P, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)

theorem orthant_invariant {I : Type*} [Fintype I] (F : (I → ℝ) → I → ℝ)
    (c : ℝ → I → ℝ) (T : ℝ) (hT : 0 ≤ T) (hF : LocallyLipschitz F)
    (hboundary : ∀ x, (∀ j, 0 ≤ x j) → ∀ i, x i = 0 → 0 ≤ F x i)
    (hc : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => c s i) (F (c t) i) (Icc 0 T) t)
    (hinit : ∀ i, 0 ≤ c 0 i) : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ c t i := by
  let clip : (I → ℝ) → I → ℝ := fun x i => max (x i) 0
  have hclip : Continuous clip := by unfold clip; fun_prop
  have hcont : ContinuousOn c (Icc 0 T) :=
    fun t ht => (hasDerivWithinAt_pi.mpr (hc t ht)).continuousWithinAt
  let s := c '' Icc 0 T ∪ (clip ∘ c) '' Icc 0 T
  have hs : IsCompact s := (isCompact_Icc.image_of_continuousOn hcont).union
    (isCompact_Icc.image_of_continuousOn (hclip.comp_continuousOn hcont))
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hF.locallyLipschitzOn
  let P := fun t => ∑ i, (min (c t i) 0)^2
  let D := fun t => ∑ i, 2 * min (c t i) 0 * F (c t) i
  have hPD t (ht : t ∈ Icc 0 T) : HasDerivWithinAt P (D t) (Icc 0 T) t :=
    HasDerivWithinAt.fun_sum fun i _ => by
      simpa only [Function.comp_def] using (penalty_slope (c t i)).comp_hasDerivWithinAt t (hc t ht i)
  have hcP : ContinuousOn P (Icc 0 T) := fun t ht => (hPD t ht).continuousWithinAt
  have hP0 : P 0 ≤ 0 := by simp [P, min_eq_right (hinit _)]
  let L : ℝ := (Fintype.card I : ℝ) * (2 * K)
  have hineq t (ht : t ∈ Icc 0 T) : D t ≤ L * P t := by
    have hx : c t ∈ s := Or.inl ⟨t, ht, rfl⟩
    have hy : clip (c t) ∈ s := Or.inr ⟨t, ht, rfl⟩
    exact penalty_bound F (c t) K hboundary (hK.dist_le_mul _ hx _ hy)
  let Q := fun t => Real.exp ((-L)*t) * P t
  have hQ t (ht : t ∈ Icc 0 T) : HasDerivWithinAt Q
      (Real.exp ((-L)*t) * (D t - L * P t)) (Icc 0 T) t := by
    have hl : HasDerivAt (fun u : ℝ => (-L)*u) (-L) t := by
      simpa using (hasDerivAt_id' t).const_mul (-L)
    convert hl.exp.hasDerivWithinAt.mul (hPD t ht) using 1
    ring
  have hm : AntitoneOn Q (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hQ t ht).continuousWithinAt)
      (fun t ht => (hQ t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hineq t (interior_subset ht)))
  intro t ht i
  have hPt : P t ≤ 0 := by
    have hg := (hm (left_mem_Icc.mpr hT) ht ht.1).trans (by simpa [Q] using hP0)
    exact nonpos_of_mul_nonpos_right hg (Real.exp_pos _)
  have hi : (min (c t i) 0)^2 ≤ P t :=
    Finset.single_le_sum (f := fun j => (min (c t j) 0)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  by_contra! hneg
  rw [min_eq_left hneg.le] at hi
  exact (not_lt_of_ge (hi.trans hPt)) (sq_pos_of_ne_zero hneg.ne)

end CRN
