import Statements

set_option linter.unusedVariables false

/-!
# NO — proofs

Finite-dimensional real Schmidt/Eckart–Young formalization of natural orbitals
and optimal rank-`k` truncation for two-electron wavefunctions in their natural
principal expansion.
-/

open scoped BigOperators
open Module

namespace NO
variable {n : ℕ}

variable {n : ℕ}

lemma diagOp_basis (c : Fin n → ℝ) (i : Fin n) :
    diagOp c (orbBasis n i) = c i • orbBasis n i := by
  have hproj : ∀ d : Fin n, EuclideanSpace.projₗ (𝕜 := ℝ) d (orbBasis n i) = if d = i then (1 : ℝ) else 0 := by
    intro d
    simp [orbBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  unfold diagOp
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply, hproj]
  rw [Finset.sum_eq_single i]
  · simp [orbBasis, EuclideanSpace.basisFun_apply]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma norm_basis (i : Fin n) : ‖orbBasis n i‖ = 1 := by
  simp [orbBasis]

lemma inner_basis_self (i : Fin n) : inner ℝ (orbBasis n i) (orbBasis n i) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_basis, one_pow]

lemma eq_of_inner_basis {x y : Orb n}
    (h : ∀ i : Fin n, inner ℝ (orbBasis n i) x = inner ℝ (orbBasis n i) y) : x = y := by
  have hx : ∑ i : Fin n, inner ℝ (orbBasis n i) x • orbBasis n i = x :=
    (orbBasis n).sum_repr' x
  have hy : ∑ i : Fin n, inner ℝ (orbBasis n i) y • orbBasis n i = y :=
    (orbBasis n).sum_repr' y
  rw [← hx, ← hy]
  exact Finset.sum_congr rfl (fun i _ => by rw [h i])

lemma hsSq_nonneg (T : CoeffOp n) : 0 ≤ hsSq T := by
  unfold hsSq
  exact Finset.sum_nonneg (fun i _ => by positivity)

lemma hsSq_eq_zero (T : CoeffOp n) : hsSq T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖T (orbBasis n i)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h
    have hTi : ∀ i : Fin n, T (orbBasis n i) = 0 := by
      intro i
      have h2 : ‖T (orbBasis n i)‖ = 0 := by
        have := hterm i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp this
      exact norm_eq_zero.mp h2
    apply LinearMap.ext
    intro x
    change T x = 0
    have hx : x = ∑ i : Fin n, inner ℝ (orbBasis n i) x • orbBasis n i :=
      ((orbBasis n).sum_repr' x).symm
    rw [hx]
    rw [map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_smul, hTi i, smul_zero]
  · intro h
    subst h
    simp [hsSq]

lemma hsInner_self (T : CoeffOp n) : hsInner T T = hsSq T := by
  unfold hsInner hsSq
  exact Finset.sum_congr rfl (fun i _ => real_inner_self_eq_norm_sq _)

lemma hsSq_sub (A B : CoeffOp n) :
    hsSq (A - B) = hsSq A + hsSq B - 2 * hsInner A B := by
  unfold hsSq hsInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [LinearMap.sub_apply, norm_sub_sq_real]; ring)

lemma hsSq_diag (c : Fin n → ℝ) : hsSq (diagOp c) = ∑ i, c i ^ 2 := by
  unfold hsSq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diagOp_basis, norm_smul, mul_pow, norm_basis, one_pow, mul_one]
  rw [Real.norm_eq_abs, sq_abs]

lemma hsInner_diag_diag (a b : Fin n → ℝ) :
    hsInner (diagOp a) (diagOp b) = ∑ i, a i * b i := by
  unfold hsInner
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diagOp_basis, diagOp_basis, inner_smul_left, inner_smul_right, inner_basis_self]
  simp


lemma inner_basis_basis (i j : Fin n) :
    inner ℝ (orbBasis n i) (orbBasis n j) = if i = j then (1 : ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    simp [inner_basis_self]
  · rw [if_neg h]
    exact (orbBasis n).orthonormal.2 h

lemma proj_basis_eq (x : Orb n) (i : Fin n) :
    EuclideanSpace.projₗ (𝕜 := ℝ) i x = inner ℝ (orbBasis n i) x := by
  -- both equal x i (in coordinates)
  have h1 : EuclideanSpace.projₗ (𝕜 := ℝ) i x = x.ofLp i := by simp
  rw [h1]
  rw [show orbBasis n i = EuclideanSpace.single i (1 : ℝ) from by
    simp [orbBasis, EuclideanSpace.basisFun_apply]]
  rw [EuclideanSpace.inner_single_left]
  simp

lemma diagOp_inner_basis (c : Fin n → ℝ) (i : Fin n) (y : Orb n) :
    inner ℝ (orbBasis n i) (diagOp c y) = c i * inner ℝ (orbBasis n i) y := by
  unfold diagOp
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply]
  rw [show (∑ x : Fin n, EuclideanSpace.projₗ (𝕜 := ℝ) x y • (c x • orbBasis n x))
      = ∑ x : Fin n, (c x * inner ℝ (orbBasis n x) y) • orbBasis n x from by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [proj_basis_eq, smul_smul, mul_comm (inner ℝ (orbBasis n x) y) (c x)]]
  rw [inner_sum]
  have hterm : ∀ x : Fin n,
      inner ℝ (orbBasis n i) ((c x * inner ℝ (orbBasis n x) y) • orbBasis n x)
        = c x * inner ℝ (orbBasis n x) y * (if i = x then (1 : ℝ) else 0) := by
    intro x
    rw [inner_smul_right, inner_basis_basis]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [show i ≠ x from Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma adjoint_diagOp_basis (c : Fin n → ℝ) (i : Fin n) :
    LinearMap.adjoint (diagOp c) (orbBasis n i) = c i • orbBasis n i := by
  apply eq_of_inner_basis
  intro j
  have h1 : inner ℝ (orbBasis n j) (LinearMap.adjoint (diagOp c) (orbBasis n i))
      = inner ℝ (diagOp c (orbBasis n j)) (orbBasis n i) :=
    LinearMap.adjoint_inner_right (diagOp c) (orbBasis n j) (orbBasis n i)
  have h2 : inner ℝ (orbBasis n j) (c i • orbBasis n i) = c i * inner ℝ (orbBasis n j) (orbBasis n i) := by
    rw [inner_smul_right]
  rw [h1, diagOp_basis, h2]
  have h3 : inner ℝ (c j • orbBasis n j) (orbBasis n i)
      = c j * inner ℝ (orbBasis n j) (orbBasis n i) := by
    rw [inner_smul_left]
    simp
  rw [h3]
  rw [inner_basis_basis j i]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma rdm_diag (c : Fin n → ℝ) (i : Fin n) :
    rdmOp (diagOp c) (orbBasis n i) = natOcc c i • orbBasis n i := by
  unfold rdmOp natOcc
  rw [LinearMap.smul_apply, LinearMap.comp_apply, adjoint_diagOp_basis, map_smul, diagOp_basis]
  rw [smul_smul, smul_smul]
  congr 1
  ring

lemma natOcc_nonneg (c : Fin n → ℝ) (i : Fin n) : 0 ≤ natOcc c i := by
  unfold natOcc
  positivity

lemma natOcc_sum (c : Fin n → ℝ) : ∑ i, natOcc c i = 2 * hsSq (diagOp c) := by
  rw [hsSq_diag, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold natOcc
  ring

lemma hsSq_smul (s : ℝ) (T : CoeffOp n) : hsSq (s • T) = s ^ 2 * hsSq T := by
  unfold hsSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma hsInner_smul_right (s : ℝ) (A B : CoeffOp n) :
    hsInner A (s • B) = s * hsInner A B := by
  unfold hsInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply, inner_smul_right]

lemma diag_trunc_inner (c : Fin n → ℝ) (k : ℕ) :
    hsInner (diagOp c) (truncOp k c) = truncNormSq k c := by
  unfold truncOp truncNormSq hsInner
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diagOp_basis]
  rw [diagOp_basis (c := fun i : Fin n => if (i : ℕ) < k then c i else 0) i]
  by_cases h : (i : ℕ) < k
  · rw [if_pos h, if_pos h]
    simp only [inner_smul_left, inner_smul_right, inner_basis_self]
    simp
    ring
  · rw [if_neg h, if_neg h]
    simp

lemma trunc_norm (c : Fin n → ℝ) (k : ℕ) :
    hsSq (truncOp k c) = truncNormSq k c := by
  unfold truncOp truncNormSq
  rw [hsSq_diag]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : (i : ℕ) < k <;> simp [h]

lemma trunc_error (c : Fin n → ℝ) (k : ℕ) :
    hsSq (diagOp c - truncOp k c) = tailWeightSq k c := by
  rw [hsSq_sub, hsSq_diag, trunc_norm, diag_trunc_inner]
  unfold tailWeightSq truncNormSq
  have hc : ∑ i : Fin n, c i ^ 2 - ∑ i : Fin n, (if (i : ℕ) < k then c i ^ 2 else 0)
      = ∑ i : Fin n, (if (i : ℕ) < k then 0 else c i ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (i : ℕ) < k <;> simp [h]
  have hmain : ∑ i : Fin n, c i ^ 2
      = ∑ i : Fin n, (if (i : ℕ) < k then c i ^ 2 else 0)
        + ∑ i : Fin n, (if (i : ℕ) < k then 0 else c i ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (i : ℕ) < k <;> simp [h]
  linarith

lemma truncNormSq_pos_iff {c : Fin n → ℝ} {k : ℕ} (h : 0 < truncNormSq k c) :
    Real.sqrt (truncNormSq k c) ≠ 0 := by
  exact ne_of_gt (Real.sqrt_pos.mpr h)

lemma normalized_norm {c : Fin n → ℝ} {k : ℕ} (h : 0 < truncNormSq k c) :
    hsSq (normalizedTrunc k c) = 1 := by
  unfold normalizedTrunc
  rw [hsSq_smul, trunc_norm]
  have hsqrt : Real.sqrt (truncNormSq k c) ≠ 0 := truncNormSq_pos_iff h
  field_simp [hsqrt]
  rw [Real.sq_sqrt (le_of_lt h)]

lemma normalized_overlap {c : Fin n → ℝ} {k : ℕ} (h : 0 < truncNormSq k c) :
    hsInner (diagOp c) (normalizedTrunc k c) = Real.sqrt (truncNormSq k c) := by
  unfold normalizedTrunc
  rw [hsInner_smul_right, diag_trunc_inner]
  have hsq : Real.sqrt (truncNormSq k c) * Real.sqrt (truncNormSq k c) = truncNormSq k c := Real.mul_self_sqrt (le_of_lt h)
  have hne : truncNormSq k c ≠ 0 := ne_of_gt h
  have hsqrt : Real.sqrt (truncNormSq k c) ≠ 0 := truncNormSq_pos_iff h
  field_simp [hsqrt]
  linarith [hsq]

lemma normalized_distance {c : Fin n → ℝ} {k : ℕ} (h : 0 < truncNormSq k c)
    (hunit : hsSq (diagOp c) = 1) :
    hsSq (diagOp c - normalizedTrunc k c) =
      2 - 2 * Real.sqrt (truncNormSq k c) := by
  rw [hsSq_sub, hunit, normalized_norm h, normalized_overlap h]
  ring


lemma hsSq_partial_le {ι : Type*} [Fintype ι] (T : CoeffOp n) {w : ι → Orb n}
    (hw : Orthonormal ℝ w) :
    ∑ j : ι, ‖T (w j)‖ ^ 2 ≤ hsSq T := by
  have hexp : ∀ j : ι, ‖T (w j)‖ ^ 2 = ∑ i : Fin n, ‖inner ℝ (orbBasis n i) (T (w j))‖ ^ 2 :=
    fun j => ((orbBasis n).sum_sq_norm_inner_right (T (w j))).symm
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin n, ∑ j : ι, ‖inner ℝ (orbBasis n i) (T (w j))‖ ^ 2 ≤
      ‖(LinearMap.adjoint T) (orbBasis n i)‖ ^ 2 := by
    intro i
    have hcomm : ∀ j : ι, ‖inner ℝ (orbBasis n i) (T (w j))‖ ^ 2
        = ‖inner ℝ (w j) ((LinearMap.adjoint T) (orbBasis n i))‖ ^ 2 := by
      intro j
      rw [← LinearMap.adjoint_inner_left T (w j) (orbBasis n i)]
      rw [real_inner_comm (w j) ((LinearMap.adjoint T) (orbBasis n i))]
    simp_rw [hcomm]
    have h := Orthonormal.sum_inner_products_le (x := (LinearMap.adjoint T) (orbBasis n i))
      (v := w) (s := Finset.univ) hw
    simpa using h
  calc ∑ i : Fin n, ∑ j : ι, ‖inner ℝ (orbBasis n i) (T (w j))‖ ^ 2
      ≤ ∑ i : Fin n, ‖(LinearMap.adjoint T) (orbBasis n i)‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hrow i)
    _ = hsSq T := by
        have e1 : ∀ i : Fin n, ‖(LinearMap.adjoint T) (orbBasis n i)‖ ^ 2
            = ∑ j : Fin n, ‖inner ℝ (orbBasis n j) ((LinearMap.adjoint T) (orbBasis n i))‖ ^ 2 :=
          fun i => ((orbBasis n).sum_sq_norm_inner_right _).symm
        simp_rw [e1]
        rw [Finset.sum_comm]
        unfold hsSq
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h2 : ∀ i : Fin n, inner ℝ (orbBasis n j) ((LinearMap.adjoint T) (orbBasis n i))
            = inner ℝ (T (orbBasis n j)) (orbBasis n i) :=
          fun i => LinearMap.adjoint_inner_right T (orbBasis n j) (orbBasis n i)
        simp_rw [h2]
        have h3 : ∀ i : Fin n, ‖inner ℝ (T (orbBasis n j)) (orbBasis n i)‖
            = ‖inner ℝ (orbBasis n i) (T (orbBasis n j))‖ := by
          intro i
          rw [real_inner_comm (orbBasis n i) (T (orbBasis n j))]
        simp_rw [h3]
        exact (orbBasis n).sum_sq_norm_inner_right (T (orbBasis n j))


open Classical in
lemma weight_ineq (c : Fin n → ℝ) (hc : OrderedWeights c) (k : ℕ) (z : Fin n → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hsum : ∑ i, z i ≤ (k : ℝ)) :
    ∑ i, c i ^ 2 * z i ≤ ∑ i : Fin n, if (i : ℕ) < k then c i ^ 2 else 0 := by
  set A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k) with hA
  set B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < k) with hB
  have hsplit : ∑ i : Fin n, z i = ∑ i ∈ A, z i + ∑ i ∈ B, z i := by
    rw [hA, hB]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < k) z).symm
  have hsplitc : ∑ i : Fin n, (if (i : ℕ) < k then c i ^ 2 else 0) = ∑ i ∈ A, c i ^ 2 := by
    rw [hA, Finset.sum_filter]
  have hsplitL : ∑ i : Fin n, c i ^ 2 * z i =
      ∑ i ∈ A, c i ^ 2 * z i + ∑ i ∈ B, c i ^ 2 * z i := by
    rw [hA, hB]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < k)
      (fun i => c i ^ 2 * z i)).symm
  rw [hsplitc]
  by_cases hk : k < n
  · -- general case k < n
    set kf : Fin n := ⟨k, hk⟩ with hkf
    have hcardN : A.card = k := by
      have himg : A.image (Fin.val : Fin n → ℕ) = Finset.range k := by
        ext x
        simp only [Finset.mem_image, Finset.mem_range, hA, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          exact ⟨⟨x, lt_trans hx hk⟩, hx, rfl⟩
      have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
      have h := congrArg Finset.card himg
      rw [Finset.card_image_of_injective A hinj, Finset.card_range] at h
      exact h
    have hcard : (A.card : ℝ) = (k : ℝ) := by exact_mod_cast hcardN
    have htermA : ∀ i ∈ A, c i ^ 2 * z i ≤ c i ^ 2 := by
      intro i _
      nlinarith [sq_nonneg (c i), hz1 i]
    have htermB : ∀ i ∈ B, c i ^ 2 * z i ≤ c kf ^ 2 * z i := by
      intro i hi
      have hiB : ¬ (i : ℕ) < k := by
        have hmem := hi
        rw [hB] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hki : kf ≤ i := Nat.le_of_not_lt hiB
      have hc2 : c i ^ 2 ≤ c kf ^ 2 := hc kf i hki
      exact mul_le_mul_of_nonneg_right hc2 (hz0 i)
    have hBz : ∑ i ∈ B, z i ≤ (k : ℝ) - ∑ i ∈ A, z i := by
      rw [hsplit] at hsum; linarith
    have hBbz : ∑ i ∈ B, c i ^ 2 * z i ≤ c kf ^ 2 * ((k : ℝ) - ∑ i ∈ A, z i) := by
      have hsumB : ∑ i ∈ B, c i ^ 2 * z i ≤ ∑ i ∈ B, c kf ^ 2 * z i :=
        Finset.sum_le_sum htermB
      rw [← Finset.mul_sum] at hsumB
      have hck : 0 ≤ c kf ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_left hBz hck
      linarith
    have hnonneg : 0 ≤ ∑ i ∈ A, (c i ^ 2 - c kf ^ 2) * (1 - z i) := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have hiA : (i : ℕ) < k := by
        have hmem := hi
        rw [hA] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hle : i ≤ kf := Nat.le_of_lt hiA
      have hc2 : c kf ^ 2 ≤ c i ^ 2 := hc i kf hle
      have hz : 0 ≤ 1 - z i := by linarith [hz1 i]
      exact mul_nonneg (by linarith) hz
    have hident : ∑ i ∈ A, (c i ^ 2 - c kf ^ 2) * (1 - z i)
        = (∑ i ∈ A, c i ^ 2) - (∑ i ∈ A, c i ^ 2 * z i)
          - c kf ^ 2 * ((k : ℝ) - ∑ i ∈ A, z i) := by
      have h1 : ∑ i ∈ A, (c i ^ 2 - c kf ^ 2) * (1 - z i)
          = ∑ i ∈ A, (c i ^ 2 * (1 - z i) - c kf ^ 2 * (1 - z i)) := by
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, Finset.sum_sub_distrib]
      have h2 : ∑ i ∈ A, c i ^ 2 * (1 - z i) = (∑ i ∈ A, c i ^ 2) - ∑ i ∈ A, c i ^ 2 * z i := by
        have h3 : ∀ i : Fin n, c i ^ 2 * (1 - z i) = c i ^ 2 - c i ^ 2 * z i := fun i => by ring
        simp_rw [h3]
        rw [Finset.sum_sub_distrib]
      have h4 : ∑ i ∈ A, c kf ^ 2 * (1 - z i) = c kf ^ 2 * ((k : ℝ) - ∑ i ∈ A, z i) := by
        have h5 : ∀ i : Fin n, c kf ^ 2 * (1 - z i) = c kf ^ 2 - c kf ^ 2 * z i := fun i => by ring
        simp_rw [h5]
        rw [Finset.sum_sub_distrib]
        have h6 : ∑ i ∈ A, c kf ^ 2 = c kf ^ 2 * (k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
        rw [h6, mul_sub, Finset.mul_sum]
      rw [h2, h4]
    have hmain : c kf ^ 2 * ((k : ℝ) - ∑ i ∈ A, z i) ≤
        (∑ i ∈ A, c i ^ 2) - ∑ i ∈ A, c i ^ 2 * z i := by
      linarith
    have hA' : ∑ i ∈ A, c i ^ 2 * z i ≤ ∑ i ∈ A, c i ^ 2 := Finset.sum_le_sum htermA
    linarith [hsplitL, hBbz, hmain, hA']
  · -- k ≥ n: every index is truncated
    have hall : ∀ i : Fin n, (i : ℕ) < k := by
      intro i
      have := i.isLt
      omega
    have hterm : ∀ i : Fin n, c i ^ 2 * z i ≤ c i ^ 2 := fun i => by
      nlinarith [sq_nonneg (c i), hz1 i]
    have hsumA : ∑ i ∈ A, c i ^ 2 = ∑ i : Fin n, c i ^ 2 := by
      rw [hA]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [if_pos (hall i)]
    rw [hsplitL]
    have hBempty : B = ∅ := by
      rw [hB]
      ext i
      simp [hall i]
    rw [hBempty]
    simp only [Finset.sum_empty, add_zero]
    exact Finset.sum_le_sum (fun i _ => hterm i)


lemma tail_eq_sub_prefix (c : Fin n → ℝ) (k : ℕ) :
    tailWeightSq k c = (∑ i, c i ^ 2) - ∑ i : Fin n, if (i : ℕ) < k then c i ^ 2 else 0 := by
  unfold tailWeightSq
  have h : ∑ i : Fin n, c i ^ 2
      = ∑ i : Fin n, (if (i : ℕ) < k then c i ^ 2 else 0)
        + ∑ i : Fin n, (if (i : ℕ) < k then 0 else c i ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : (i : ℕ) < k <;> simp [hi]
  linarith

theorem optimal_unnormalized (c : Fin n → ℝ) (hc : OrderedWeights c) (k : ℕ) (X : CoeffOp n)
    (hX : RankLe X k) :
    tailWeightSq k c ≤ hsSq (diagOp c - X) := by
  classical
  set V : Submodule ℝ (Orb n) := LinearMap.ker X with hV
  set m : ℕ := Module.finrank ℝ V with hm
  let bV : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
  let w : Fin m → Orb n := fun j => ((bV j : V) : Orb n)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro j k
    have hjk := orthonormal_iff_ite.mp (bV).orthonormal j k
    simpa [w] using hjk
  have hXw : ∀ j : Fin m, X (w j) = 0 := by
    intro j
    have hmem : w j ∈ LinearMap.ker X := (bV j).property
    exact LinearMap.mem_ker.mp hmem
  have hstat : ∑ j : Fin m, ‖(diagOp c - X) (w j)‖ ^ 2 ≤ hsSq (diagOp c - X) :=
    hsSq_partial_le (diagOp c - X) hw
  have hstat' : ∑ j : Fin m, ‖diagOp c (w j)‖ ^ 2 ≤ hsSq (diagOp c - X) := by
    refine le_trans (le_of_eq ?_) hstat
    exact Finset.sum_congr rfl (fun j _ => by rw [LinearMap.sub_apply, hXw j, sub_zero])
  have hval : ∀ j : Fin m, ‖diagOp c (w j)‖ ^ 2
      = ∑ i : Fin n, (c i * inner ℝ (orbBasis n i) (w j)) ^ 2 := by
    intro j
    rw [← (orbBasis n).sum_sq_norm_inner_right (diagOp c (w j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [diagOp_inner_basis c i (w j), Real.norm_eq_abs, sq_abs]
  let wt : Fin n → ℝ := fun i => ∑ j : Fin m, (inner ℝ (orbBasis n i) (w j)) ^ 2
  have hEq1 : ∑ j : Fin m, ‖diagOp c (w j)‖ ^ 2 = ∑ i : Fin n, c i ^ 2 * wt i := by
    simp_rw [hval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold wt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hwtnonneg : ∀ i : Fin n, 0 ≤ wt i := fun i =>
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hwtle : ∀ i : Fin n, wt i ≤ 1 := by
    intro i
    unfold wt
    have h := Orthonormal.sum_inner_products_le (x := orbBasis n i) (v := w) (s := Finset.univ) hw
    have hcomm : ∀ j : Fin m, (inner ℝ (orbBasis n i) (w j)) ^ 2
        = ‖inner ℝ (w j) (orbBasis n i)‖ ^ 2 := by
      intro j
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm (orbBasis n i) (w j)]
    simp_rw [hcomm]
    simpa [norm_basis] using h
  have hsumW : ∑ i : Fin n, wt i = (m : ℝ) := by
    unfold wt
    rw [Finset.sum_comm]
    have hcrow : ∀ j : Fin m, ∑ i : Fin n, (inner ℝ (orbBasis n i) (w j)) ^ 2 = 1 := by
      intro j
      have hlj : ‖w j‖ = 1 := hw.norm_eq_one j
      have h := (orbBasis n).sum_sq_norm_inner_right (w j)
      rw [hlj, one_pow] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hcrow]
    simp
  let z : Fin n → ℝ := fun i => 1 - wt i
  have hz0 : ∀ i, 0 ≤ z i := fun i => by unfold z; linarith [hwtle i]
  have hz1 : ∀ i, z i ≤ 1 := fun i => by unfold z; linarith [hwtnonneg i]
  have hzsum : ∑ i, z i ≤ (k : ℝ) := by
    have hzval : ∑ i : Fin n, z i = (n : ℝ) - (m : ℝ) := by
      unfold z
      rw [Finset.sum_sub_distrib, hsumW]
      have h1 : ∑ i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
      rw [h1]
    rw [hzval]
    have hrn := LinearMap.finrank_range_add_finrank_ker X
    rw [finrank_euclideanSpace_fin] at hrn
    have hcast : ((Module.finrank ℝ (LinearMap.range X) : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hX
    have hnm : (n : ℝ) - (m : ℝ) = ((Module.finrank ℝ (LinearMap.range X) : ℕ) : ℝ) := by
      have hcast2 := congrArg (fun t : ℕ => (t : ℝ)) hrn
      push_cast at hcast2
      linarith
    linarith
  have hineq := weight_ineq c hc k z hz0 hz1 hzsum
  have hzrel : ∑ i : Fin n, c i ^ 2 * wt i
      = (∑ i : Fin n, c i ^ 2) - ∑ i : Fin n, c i ^ 2 * z i := by
    unfold z
    have h : ∀ i : Fin n, c i ^ 2 * (1 - wt i) = c i ^ 2 - c i ^ 2 * wt i := fun i => by ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib]
    ring
  have htail := tail_eq_sub_prefix c k
  calc tailWeightSq k c
      = (∑ i, c i ^ 2) - ∑ i : Fin n, if (i : ℕ) < k then c i ^ 2 else 0 := htail
    _ ≤ (∑ i, c i ^ 2) - ∑ i, c i ^ 2 * z i := by linarith
    _ = ∑ i, c i ^ 2 * wt i := hzrel.symm
    _ = ∑ j : Fin m, ‖diagOp c (w j)‖ ^ 2 := hEq1.symm
    _ ≤ hsSq (diagOp c - X) := hstat'

/-- Expanded action of a diagonal operator in the orthonormal basis. -/
lemma diagOp_apply_sum (d : Fin n → ℝ) (x : Orb n) :
    diagOp d x = ∑ i : Fin n, (d i * inner ℝ (orbBasis n i) x) • orbBasis n i := by
  conv_lhs => rw [← (orbBasis n).sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, diagOp_basis, smul_smul, mul_comm]

/-- The rank of an unnormalised rank-`k` truncation is at most `k`. -/
lemma rank_truncOp_le (c : Fin n → ℝ) (k : ℕ) : RankLe (truncOp k c) k := by
  classical
  let ι := {i : Fin n // (i : ℕ) < k}
  let b : ι → Orb n := fun i => c i.1 • orbBasis n i.1
  have htrunc_eq : truncOp k c =
      ∑ i ∈ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)),
        LinearMap.smulRight (EuclideanSpace.projₗ (𝕜 := ℝ) i) (c i • orbBasis n i) := by
    unfold truncOp diagOp
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (i : ℕ) < k <;> simp [h]
  have hsub : LinearMap.range (truncOp k c) ≤ Submodule.span ℝ (Set.range b) := by
    rintro y ⟨x, rfl⟩
    rw [htrunc_eq, LinearMap.sum_apply]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hi' : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
    rw [LinearMap.smulRight_apply]
    have hmem : c i • orbBasis n i ∈ Submodule.span ℝ (Set.range b) := by
      exact Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩
    exact Submodule.smul_mem _ _ hmem
  have hcard : Fintype.card ι ≤ k := by
    let emb : ι → Fin k := fun i => ⟨i.1.1, i.2⟩
    have hinj : Function.Injective emb := by
      intro i j hij
      have hv : i.1.1 = j.1.1 := by
        have h := congrArg (fun z : Fin k => z.val) hij
        simpa [emb] using h
      exact Subtype.ext (Fin.ext hv)
    calc Fintype.card ι ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective emb hinj
      _ = k := Fintype.card_fin k
  calc Module.finrank ℝ (LinearMap.range (truncOp k c))
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range b)) := Submodule.finrank_mono hsub
    _ = (Set.range b).finrank ℝ := rfl
    _ ≤ Fintype.card ι := finrank_range_le_card b
    _ ≤ k := hcard

/-- A nonzero scalar multiple has the same range. -/
lemma range_smul_eq_of_ne (a : ℝ) (ha : a ≠ 0) (X : CoeffOp n) :
    LinearMap.range (a • X) = LinearMap.range X := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨a • x, ?_⟩
    simp [map_smul]
  · rintro ⟨x, rfl⟩
    refine ⟨a⁻¹ • x, ?_⟩
    simp [map_smul, smul_smul, ha]

/-- The renormalised rank-`k` truncation still has rank at most `k`. -/
lemma rank_normalizedTrunc_le (c : Fin n → ℝ) (k : ℕ) (h : 0 < truncNormSq k c) :
    RankLe (normalizedTrunc k c) k := by
  have ha : (Real.sqrt (truncNormSq k c))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr h))
  unfold RankLe normalizedTrunc
  rw [range_smul_eq_of_ne _ ha]
  exact rank_truncOp_le c k

/-- A rank-`k` bound is preserved by scalar multiplication. -/
lemma rankLe_smul {X : CoeffOp n} {k : ℕ} (a : ℝ) (hX : RankLe X k) :
    RankLe (a • X) k := by
  have hle : LinearMap.range (a • X) ≤ LinearMap.range X := by
    rintro y ⟨x, rfl⟩
    exact ⟨a • x, by simp [map_smul]⟩
  unfold RankLe at hX ⊢
  exact (Submodule.finrank_mono hle).trans hX

/-- The diagonal operator is self-adjoint. -/
lemma adjoint_diagOp (c : Fin n → ℝ) :
    LinearMap.adjoint (diagOp c) = diagOp c := by
  apply LinearMap.ext
  intro x
  apply eq_of_inner_basis
  intro i
  rw [LinearMap.adjoint_inner_right (diagOp c) (orbBasis n i) x,
    diagOp_basis, inner_smul_left, diagOp_inner_basis]
  simp

/-- **Optimality among unit-norm rank-`k` approximations.** -/
theorem optimal_normalized (c : Fin n → ℝ) (hc : OrderedWeights c)
    (hunit : hsSq (diagOp c) = 1) (k : ℕ) (hpos : 0 < truncNormSq k c)
    (X : CoeffOp n) (hXrank : RankLe X k) (hXnorm : hsSq X = 1) :
    2 - 2 * Real.sqrt (truncNormSq k c) ≤ hsSq (diagOp c - X) := by
  let s : ℝ := hsInner (diagOp c) X
  have herrX : hsSq (diagOp c - X) = 2 - 2 * s := by
    rw [hsSq_sub, hunit, hXnorm]
    unfold s
    ring
  have htail : tailWeightSq k c = 1 - truncNormSq k c := by
    have h := hsSq_sub (diagOp c) (truncOp k c)
    rw [trunc_error, hunit, trunc_norm, diag_trunc_inner] at h
    linarith
  by_cases hs : s ≤ Real.sqrt (truncNormSq k c)
  · rw [herrX]
    linarith
  · push_neg at hs
    have hopt := optimal_unnormalized c hc k (s • X) (rankLe_smul s hXrank)
    have hscaled : hsSq (diagOp c - s • X) = 1 - s ^ 2 := by
      rw [hsSq_sub, hunit, hsSq_smul, hXnorm, hsInner_smul_right]
      unfold s
      ring
    rw [htail, hscaled] at hopt
    have hsqrtSq : (Real.sqrt (truncNormSq k c)) ^ 2 = truncNormSq k c :=
      Real.sq_sqrt (le_of_lt hpos)
    have hs_nonneg : 0 ≤ Real.sqrt (truncNormSq k c) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (s - Real.sqrt (truncNormSq k c))]

/-- The optimal lower bound is attained by the renormalised truncation. -/
theorem optimal_attained (c : Fin n → ℝ) (hc : OrderedWeights c)
    (hunit : hsSq (diagOp c) = 1) (k : ℕ) (hpos : 0 < truncNormSq k c) :
    RankLe (normalizedTrunc k c) k ∧
      hsSq (diagOp c - normalizedTrunc k c) = 2 - 2 * Real.sqrt (truncNormSq k c) :=
  ⟨rank_normalizedTrunc_le c k hpos, normalized_distance hpos hunit⟩

/-- A reindexed, nonzero-scaled orthonormal family is linearly independent. -/
lemma linearIndependent_scaled_fin {m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (c : Fin n → ℝ) (hc : ∀ t, c (f t) ≠ 0) :
    LinearIndependent ℝ (fun t : Fin m => c (f t) • orbBasis n (f t)) := by
  rw [linearIndependent_iff']
  intro s a hsum j hj
  have hb : LinearIndependent ℝ (fun t : Fin m => orbBasis n (f t)) :=
    (orbBasis n).orthonormal.linearIndependent.comp f hf
  rw [linearIndependent_iff'] at hb
  have hsum' : ∑ t ∈ s, (a t * c (f t)) • orbBasis n (f t) = 0 := by
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using hsum
  have hcoef := hb s (fun t => a t * c (f t)) hsum' j hj
  exact (mul_eq_zero.mp hcoef).resolve_right (hc j)

/-- Exact recovery of an ordered Schmidt expansion once `k` reaches its rank. -/
theorem exact_of_finrank_le (c : Fin n → ℝ) (hc : OrderedWeights c) (k : ℕ)
    (hrank : Module.finrank ℝ (LinearMap.range (diagOp c)) ≤ k) :
    truncOp k c = diagOp c := by
  classical
  unfold truncOp
  congr 1
  funext i
  by_cases hik : (i : ℕ) < k
  · simp [hik]
  · have hki : k ≤ (i : ℕ) := Nat.le_of_not_gt hik
    have hci : c i = 0 := by
      by_contra hne
      let f : Fin ((i : ℕ) + 1) → Fin n := fun t =>
        ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_of_lt i.2)⟩
      have hfinj : Function.Injective f := by
        intro t1 t2 h
        exact Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hnonzero : ∀ t : Fin ((i : ℕ) + 1), c (f t) ≠ 0 := by
        intro t
        have hle : f t ≤ i := by
          change (f t).val ≤ i.val
          exact Nat.le_of_lt_succ t.2
        have hsq : c i ^ 2 ≤ c (f t) ^ 2 := hc (f t) i hle
        have hpos : 0 < c i ^ 2 := sq_pos_of_ne_zero hne
        have hpos2 : 0 < c (f t) ^ 2 := lt_of_lt_of_le hpos hsq
        intro hzero
        rw [hzero] at hpos2
        norm_num at hpos2
      let v : Fin ((i : ℕ) + 1) → Orb n := fun t => c (f t) • orbBasis n (f t)
      have hv : LinearIndependent ℝ v := linearIndependent_scaled_fin f hfinj c hnonzero
      have hspan_le : Submodule.span ℝ (Set.range v) ≤ LinearMap.range (diagOp c) := by
        rw [Submodule.span_le]
        rintro x ⟨t, rfl⟩
        exact ⟨orbBasis n (f t), by simp [v, diagOp_basis]⟩
      have hdim_span : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = (i : ℕ) + 1 := by
        rw [finrank_span_eq_card hv]
        simp
      have hdim_range : (i : ℕ) + 1 ≤ Module.finrank ℝ (LinearMap.range (diagOp c)) := by
        rw [← hdim_span]
        exact Submodule.finrank_mono hspan_le
      omega
    simp [hik, hci]

/-- Composite result. -/
theorem Result : ResultStatement := by
  unfold ResultStatement
  exact ⟨
    (fun n T => hsSq_nonneg (n := n) T),
    (fun n T => hsSq_eq_zero (n := n) T),
    (fun n T => hsInner_self (n := n) T),
    (fun n A B => hsSq_sub (n := n) A B),
    (fun n c => hsSq_diag (n := n) c),
    (fun n c i => diagOp_basis (n := n) c i),
    (fun n c => adjoint_diagOp (n := n) c),
    (fun n c i => rdm_diag (n := n) c i),
    (fun n c i => natOcc_nonneg (n := n) c i),
    (fun n c => natOcc_sum (n := n) c),
    (fun n c k => trunc_norm (n := n) c k),
    (fun n c k => trunc_error (n := n) c k),
    (fun n c k h => normalized_norm (n := n) (c := c) (k := k) h),
    (fun n c k h => normalized_overlap (n := n) (c := c) (k := k) h),
    (fun n c k h hunit => normalized_distance (n := n) (c := c) (k := k) h hunit),
    (fun n c hc k X hX => optimal_unnormalized (n := n) c hc k X hX),
    (fun n c hc hunit k hpos X hXrank hXnorm =>
      optimal_normalized (n := n) c hc hunit k hpos X hXrank hXnorm),
    (fun n c hc hunit k hpos => optimal_attained (n := n) c hc hunit k hpos),
    (fun n c hc k hrank => exact_of_finrank_le (n := n) c hc k hrank)⟩

/-- Concrete witness: `n = 2`, `c = (4/5, 3/5)`, `k = 1`. -/
theorem witness : witnessStatement := by
  have hord : OrderedWeights witnessC := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [witnessC] at hij ⊢ <;> norm_num
  have hnorm : hsSq (diagOp witnessC) = 1 := by
    rw [hsSq_diag]
    simp [witnessC, Fin.sum_univ_two]
    norm_num
  have hprefix : truncNormSq 1 witnessC = 16 / 25 := by
    unfold truncNormSq
    simp [witnessC, Fin.sum_univ_two]
    norm_num
  have htail : tailWeightSq 1 witnessC = 9 / 25 := by
    unfold tailWeightSq
    simp [witnessC, Fin.sum_univ_two]
    norm_num
  have herror : hsSq (diagOp witnessC - truncOp 1 witnessC) = 9 / 25 := by
    rw [trunc_error, htail]
  have hpos : 0 < truncNormSq 1 witnessC := by
    rw [hprefix]; norm_num
  have hnormalized : hsSq (normalizedTrunc 1 witnessC) = 1 := normalized_norm hpos
  have hdist : hsSq (diagOp witnessC - normalizedTrunc 1 witnessC) = 2 / 5 := by
    rw [normalized_distance hpos hnorm, hprefix]
    have hsqrt : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
      rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hsqrt]
    norm_num
  exact ⟨hord, hnorm, hprefix, htail, herror, hnormalized, hdist⟩

end NO
