/-
  Weighted Matrix–Tree theorem.

  The Cauchy–Binet and incidence-minor arguments in `Proofs.MatrixTree` are due to
  Juan Pablo Traverso Gianini (Apache-2.0; see `Proofs/License.lean`).  This file extends the
  argument from unit weights to nonnegative real weights by scaling each oriented
  incidence column by the square root of its edge weight.
-/
import Proofs.MatrixTree
import Mathlib.Tactic.FieldSimp

namespace MatrixTree

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Square-root-scaled oriented incidence coefficient used for weighted Laplacians. -/
noncomputable def winc (w : Sym2 V → ℝ) (e : Sym2 V) (x : V) : ℝ :=
  Real.sqrt (w e) * (inc e x : ℝ)

lemma winc_of_not_mem {w : Sym2 V → ℝ} {e : Sym2 V} {x : V} (hx : x ∉ e) :
    winc w e x = 0 := by
  simp [winc, inc_of_not_mem hx]

lemma mem_of_winc_ne_zero {w : Sym2 V → ℝ} {e : Sym2 V} {x : V}
    (hx : winc w e x ≠ 0) : x ∈ e := by
  by_contra h
  exact hx (winc_of_not_mem h)

lemma winc_mul_self {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {e : Sym2 V}
    (he : ¬ e.IsDiag) (x : V) :
    winc w e x * winc w e x = w e * (if x ∈ e then 1 else 0) := by
  by_cases hx : x ∈ e
  · rw [if_pos hx]
    have hi : (inc e x : ℝ) * (inc e x : ℝ) = 1 := by
      exact_mod_cast inc_mul_self he x |>.trans (if_pos hx)
    simp only [winc]
    nlinarith [Real.sq_sqrt (hw e), hi]
  · rw [if_neg hx, winc_of_not_mem hx]
    ring

lemma winc_mul_winc_of_ne {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {e : Sym2 V}
    (he : ¬ e.IsDiag) {x y : V} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    winc w e x * winc w e y = -w e := by
  have hi : (inc e x : ℝ) * (inc e y : ℝ) = -1 := by
    exact_mod_cast inc_mul_inc_of_ne he hxy hx hy
  simp only [winc]
  nlinarith [Real.sq_sqrt (hw e), hi]

/-- Weighted degree matrix, with the weight of every incident edge included once. -/
noncomputable def weightedDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun x => ∑ e ∈ G.edgeFinset, if x ∈ e then w e else 0

/-- Weighted adjacency matrix; nonedges have weight zero. -/
noncomputable def weightedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y => if G.Adj x y then w s(x, y) else 0

/-- The real symmetric weighted Laplacian `D - A`. -/
noncomputable def weightedLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  weightedDegMatrix G w - weightedAdjMatrix G w

@[simp] lemma weightedAdjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (x y : V) :
    weightedAdjMatrix G w x y = if G.Adj x y then w s(x, y) else 0 := rfl

@[simp] lemma weightedDegMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (x y : V) :
    weightedDegMatrix G w x y = if x = y then ∑ e ∈ G.edgeFinset, if x ∈ e then w e else 0 else 0 := rfl

lemma weightedLapMatrix_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (x y : V) :
    weightedLapMatrix G w x y = ∑ e ∈ G.edgeFinset, winc w e x * winc w e y := by
  simp only [weightedLapMatrix, Matrix.sub_apply, weightedAdjMatrix_apply,
    weightedDegMatrix_apply]
  by_cases hxy : x = y
  · subst y
    rw [Finset.sum_congr rfl fun e he =>
      winc_mul_self hw (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)) x]
    simp only [ite_true, SimpleGraph.irrefl, ite_false, sub_zero]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hx : x ∈ e <;> simp [hx]
  · have hzero : ∀ e, e ≠ s(x, y) → winc w e x * winc w e y = 0 := by
      intro e hne
      by_cases hx : x ∈ e
      · have hy : y ∉ e := fun hy => hne ((Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩)
        rw [winc_of_not_mem hy, mul_zero]
      · rw [winc_of_not_mem hx, zero_mul]
    by_cases hadj : G.Adj x y
    · rw [Finset.sum_eq_single s(x, y) (fun e _ hne => hzero e hne)
        (fun h => absurd (G.mem_edgeFinset.mpr hadj) h),
        winc_mul_winc_of_ne hw (G.not_isDiag_of_mem_edgeSet hadj) hxy
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)]
      simp [hxy, hadj]
    · rw [Finset.sum_eq_zero fun e he => hzero e (by
        rintro rfl
        exact hadj (G.mem_edgeFinset.mp he))]
      simp [hxy, hadj]

/-- Weight of a spanning tree: the product of its edge weights. -/
noncomputable def treeWeight (w : Sym2 V → ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] : ℝ :=
  ∏ e ∈ H.edgeFinset, w e

/-- Weighted spanning-tree sum over all spanning subgraphs that are trees. -/
noncomputable def weightedSpanningTreeSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∑ H : {H : SimpleGraph V // H ≤ G ∧ H.IsTree}, treeWeight w H.1

/-- Square weighted incidence matrix obtained by deleting the row of `v`. -/
noncomputable def wincMat (v : V) (g : {u // u ≠ v} → Sym2 V) (w : Sym2 V → ℝ) :
    Matrix {u // u ≠ v} {u // u ≠ v} ℝ :=
  Matrix.of fun u i => winc w (g i) u

lemma det_wincMat_eq_zero_of_not_injective (v : V) (g : {u // u ≠ v} → Sym2 V)
    (w : Sym2 V → ℝ) (hg : ¬ Function.Injective g) : (wincMat v g w).det = 0 := by
  simp only [Function.Injective, not_forall] at hg
  obtain ⟨i, j, hij, hne⟩ := hg
  exact det_zero_of_column_eq hne (fun l => by simp [wincMat, hij])

lemma det_wincMat_eq_zero_of_not_reachable (v : V) (g : {u // u ≠ v} → Sym2 V)
    (w : Sym2 V → ℝ) (hg : ∀ i, ¬ (g i).IsDiag) (u : V)
    (hu : ¬ (fromEdgeSet (Set.range g)).Reachable v u) : (wincMat v g w).det = 0 := by
  set H := fromEdgeSet (Set.range g)
  have huv : u ≠ v := by rintro rfl; exact hu (Reachable.refl _)
  rw [← exists_vecMul_eq_zero_iff]
  refine ⟨fun x => if H.Reachable u x then 1 else 0, ?_, ?_⟩
  · intro hc
    have := congrFun hc ⟨u, huv⟩
    simp at this
  · ext i
    simp only [vecMul, dotProduct, wincMat, of_apply, Pi.zero_apply, ite_mul, one_mul, zero_mul]
    have hadj := fromEdgeSet_adj_tl_hd v g hg i
    by_cases ha : H.Reachable u (tl (g i))
    · have hb : H.Reachable u (hd (g i)) := ha.trans hadj.reachable
      have hav : tl (g i) ≠ v := by rintro h; exact hu (h ▸ ha.symm)
      have hbv : hd (g i) ≠ v := by rintro h; exact hu (h ▸ hb.symm)
      rw [Fintype.sum_eq_add (⟨tl (g i), hav⟩ : {u // u ≠ v})
        ⟨hd (g i), hbv⟩]
      · simp [ha, hb, winc, inc_tl, inc_hd (hg i)]
      · intro h; exact tl_ne_hd (hg i) (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩ ⟨h1, h2⟩
        have h1' : x ≠ tl (g i) := fun h => h1 (Subtype.ext h)
        have h2' : x ≠ hd (g i) := fun h => h2 (Subtype.ext h)
        rw [winc_of_not_mem (by rw [mem_iff_tl_or_hd]; tauto)]
        simp
    · refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · apply winc_of_not_mem
        rw [mem_iff_tl_or_hd]
        rintro (h | h)
        · exact ha (h ▸ hx)
        · exact ha (hx.trans (h ▸ hadj.symm.reachable))
      · rfl

lemma wincMat_eq_cast_mul_diagonal (v : V) (g : {u // u ≠ v} → Sym2 V)
    (w : Sym2 V → ℝ) :
    wincMat v g w = ((incMat v g).map (Int.castRingHom ℝ)) *
      Matrix.diagonal (fun i => Real.sqrt (w (g i))) := by
  ext x y
  simp [wincMat, incMat, winc, Matrix.mul_diagonal, mul_comm]

lemma det_wincMat_sq_of_isTree (v : V) (g : {u // u ≠ v} → Sym2 V)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (hg : ∀ i, ¬ (g i).IsDiag)
    (hT : (fromEdgeSet (Set.range g)).IsTree) :
    (wincMat v g w).det ^ 2 = ∏ i, w (g i) := by
  rw [wincMat_eq_cast_mul_diagonal, det_mul, det_diagonal]
  have hcast : ((incMat v g).map (Int.castRingHom ℝ)).det =
      ((incMat v g).det : ℝ) := by
    exact ((Int.castRingHom ℝ).map_det (incMat v g)).symm
  rw [hcast, mul_pow]
  have hsq : ((incMat v g).det : ℝ) ^ 2 = 1 := by
    exact_mod_cast det_incMat_sq_of_isTree v g hg hT
  rw [hsq, one_mul, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  exact Real.sq_sqrt (hw (g i))

lemma det_wincMat_eq_zero_of_not_isTree (v : V) (g : {u // u ≠ v} → Sym2 V)
    (w : Sym2 V → ℝ) (hg : ∀ i, ¬ (g i).IsDiag)
    (hT : ¬ (fromEdgeSet (Set.range g)).IsTree) : (wincMat v g w).det = 0 := by
  by_cases hinj : Function.Injective g
  · obtain ⟨u, hu⟩ : ∃ u, ¬ (fromEdgeSet (Set.range g)).Reachable v u := by
      by_contra hc
      push Not at hc
      apply hT
      rw [isTree_iff_connected_and_card]
      refine ⟨(connected_iff _).mpr ⟨fun x y => (hc x).symm.trans (hc y), ⟨v⟩⟩, ?_⟩
      have hdisj : Set.range g \ Sym2.diagSet = Set.range g := by
        refine sdiff_eq_left.mpr (Set.disjoint_left.mpr ?_)
        rintro _ ⟨i, rfl⟩
        exact hg i
      rw [edgeSet_fromEdgeSet, hdisj, Nat.card_range_of_injective hinj]
      exact card_ne_add_one v
    exact det_wincMat_eq_zero_of_not_reachable v g w hg u hu
  · exact det_wincMat_eq_zero_of_not_injective v g w hinj

/-- **Weighted Matrix–Tree theorem.**  The weighted spanning-tree sum is the
principal cofactor obtained by deleting any vertex from the weighted Laplacian. -/
theorem weighted_matrix_tree (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (v : V) :
    weightedSpanningTreeSum G w =
      ((weightedLapMatrix G w).submatrix (Subtype.val : {u // u ≠ v} → V) Subtype.val).det := by
  classical
  set m := Fintype.card {u // u ≠ v} with hm
  let φ : Fin m ≃ {u // u ≠ v} := (Fintype.equivFin _).symm
  let ψ : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet := (Fintype.equivFin _).symm
  let E : Finset (Fin (Fintype.card G.edgeSet)) → Set (Sym2 V) :=
    fun T => (fun j => (ψ j : Sym2 V)) '' T
  have hψinj : Function.Injective (fun j => (ψ j : Sym2 V)) :=
    Subtype.val_injective.comp ψ.injective
  have hE : ∀ T, (fromEdgeSet (E T)).edgeSet = E T := by
    intro T
    rw [edgeSet_fromEdgeSet]
    refine sdiff_eq_left.mpr (Set.disjoint_left.mpr ?_)
    rintro _ ⟨j, _, rfl⟩
    exact G.not_isDiag_of_mem_edgeSet (ψ j).2
  let A : Matrix (Fin m) (Fin (Fintype.card G.edgeSet)) ℝ :=
    Matrix.of fun i j => winc w (ψ j : Sym2 V) (φ i)
  have hAA : ((weightedLapMatrix G w).submatrix
      (Subtype.val : {u // u ≠ v} → V) Subtype.val).submatrix φ φ = A * Aᵀ := by
    ext i j
    simp only [submatrix_apply, mul_apply, transpose_apply, A, of_apply,
      weightedLapMatrix_eq_sum G w hw]
    rw [Finset.sum_subtype G.edgeFinset (p := (· ∈ G.edgeSet)) (by simp)]
    exact (Equiv.sum_comp ψ
      (fun e : G.edgeSet => winc w (e : Sym2 V) (φ i) * winc w (e : Sym2 V) (φ j))).symm
  have hterm : ∀ S : {S : Finset (Fin (Fintype.card G.edgeSet)) // S.card = m},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det *
          (Aᵀ.submatrix (S.1.orderEmbOfFin S.2) id).det =
        if (fromEdgeSet (E S.1)).IsTree then ∏ i, w ((ψ (S.1.orderEmbOfFin S.2 i) : Sym2 V)) else 0 := by
    intro S
    set g : {u // u ≠ v} → Sym2 V := fun i =>
      (ψ (S.1.orderEmbOfFin S.2 (φ.symm i)) : Sym2 V) with hg_def
    have hg : ∀ i, ¬ (g i).IsDiag := fun i => G.not_isDiag_of_mem_edgeSet (ψ _).2
    have hrange : Set.range g = E S.1 := by
      ext e
      simp only [g, E, Set.mem_range, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, S.1.orderEmbOfFin_mem S.2 _, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j ∈ Set.range (S.1.orderEmbOfFin S.2) := by
          rw [range_orderEmbOfFin]
          exact hj
        obtain ⟨i, rfl⟩ := hj'
        exact ⟨φ i, by simp⟩
    have hsub : A.submatrix id (S.1.orderEmbOfFin S.2) = (wincMat v g w).submatrix φ φ := by
      ext i j
      simp [A, wincMat, g]
    have hprod : (∏ i, w (g i)) =
        ∏ j, w ((ψ (S.1.orderEmbOfFin S.2 j) : Sym2 V)) := by
      rw [← φ.prod_comp (fun i => w (g i))]
      apply Finset.prod_congr rfl
      intro j _
      simp [g]
    rw [← transpose_submatrix, det_transpose, hsub, det_submatrix_equiv_self, ← hrange]
    split_ifs with hT
    · rw [← sq, det_wincMat_sq_of_isTree v g w hw hg hT, hprod]
    · rw [det_wincMat_eq_zero_of_not_isTree v g w hg hT, zero_mul]
  rw [← det_submatrix_equiv_self φ, hAA, cauchy_binet,
    Finset.sum_congr rfl fun S _ => hterm S]
  have hsum :
      (∑ S : {S : Finset (Fin (Fintype.card G.edgeSet)) // S.card = m},
        if (fromEdgeSet (E S.1)).IsTree then
          ∏ j, w ((ψ (S.1.orderEmbOfFin S.2 j) : Sym2 V)) else 0) =
      ∑ S : {S : {S : Finset (Fin (Fintype.card G.edgeSet)) // S.card = m} //
        (fromEdgeSet (E S.1)).IsTree},
        ∏ j, w ((ψ (S.1.1.orderEmbOfFin S.1.2 j) : Sym2 V)) := by
    rw [← Finset.sum_filter
      (fun S : {S : Finset (Fin (Fintype.card G.edgeSet)) // S.card = m} =>
        (fromEdgeSet (E S.1)).IsTree)
      (fun S => ∏ j, w ((ψ (S.1.orderEmbOfFin S.2 j) : Sym2 V)))]
    exact Finset.sum_subtype _ (by simp) _
  rw [hsum]
  let f : {S : {S : Finset (Fin (Fintype.card G.edgeSet)) // S.card = m} //
      (fromEdgeSet (E S.1)).IsTree} → {H : SimpleGraph V // H ≤ G ∧ H.IsTree} := fun S =>
    ⟨fromEdgeSet (E S.1.1), ?_, S.2⟩
  · have hf : Function.Bijective f := by
      constructor
      · intro S S' h
        have h1 := congrArg (fun H : {H : SimpleGraph V // H ≤ G ∧ H.IsTree} => H.1.edgeSet) h
        change (fromEdgeSet (E S.1.1)).edgeSet = (fromEdgeSet (E S'.1.1)).edgeSet at h1
        simp only [hE] at h1
        have h2 : (S.1.1 : Set _) = S'.1.1 := Set.image_injective.mpr hψinj h1
        exact Subtype.ext (Subtype.ext (Finset.coe_inj.mp h2))
      · rintro ⟨H, hle, hT⟩
        let T := Finset.univ.filter (fun j => (ψ j : Sym2 V) ∈ H.edgeSet)
        have hET : E T = H.edgeSet := by
          ext e
          simp only [E, T, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact hj
          · intro he
            refine ⟨ψ.symm ⟨e, edgeSet_mono hle he⟩, ?_, ?_⟩ <;> simp [he]
        have hcard : T.card = m := by
          have h1 := Nat.card_image_of_injective hψinj (T : Set _)
          have h2 := (isTree_iff_connected_and_card.mp hT).2
          have h3 := card_ne_add_one v
          change Nat.card (E T) = _ at h1
          rw [hET] at h1
          rw [Nat.card_eq_fintype_card (α := {u // u ≠ v})] at h3
          simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1 h2
          omega
        refine ⟨⟨⟨T, hcard⟩, ?_⟩, ?_⟩
        · change (fromEdgeSet (E T)).IsTree
          rw [hET, fromEdgeSet_edgeSet]
          exact hT
        · apply Subtype.ext
          change fromEdgeSet (E T) = H
          rw [hET, fromEdgeSet_edgeSet]
    let e := Equiv.ofBijective f hf
    rw [weightedSpanningTreeSum, ← e.sum_comp]
    apply Finset.sum_congr rfl
    intro S _
    let g : {u // u ≠ v} → Sym2 V := fun i =>
      (ψ (S.1.1.orderEmbOfFin S.1.2 (φ.symm i)) : Sym2 V)
    have hprod : (∏ i, w (g i)) =
        ∏ j, w ((ψ (S.1.1.orderEmbOfFin S.1.2 j) : Sym2 V)) := by
      rw [← φ.prod_comp (fun i => w (g i))]
      apply Finset.prod_congr rfl
      intro j _
      simp [g]
    have htreeWeight : treeWeight w (fromEdgeSet (E S.1.1)) = ∏ i, w (g i) := by
      unfold treeWeight
      have heq : (fromEdgeSet (E S.1.1)).edgeFinset =
          Finset.univ.image (fun j : Fin m => (ψ (S.1.1.orderEmbOfFin S.1.2 j) : Sym2 V)) := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, hE, E, Set.mem_image, Finset.mem_coe,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj' : j ∈ Set.range (S.1.1.orderEmbOfFin S.1.2) := by
            rw [range_orderEmbOfFin]
            exact hj
          obtain ⟨i, rfl⟩ := hj'
          exact ⟨i, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨S.1.1.orderEmbOfFin S.1.2 j,
            S.1.1.orderEmbOfFin_mem S.1.2 j, rfl⟩
      have heq' : @SimpleGraph.edgeFinset V (fromEdgeSet (E S.1.1))
          (fromEdgeSet (E S.1.1)).fintypeEdgeSet =
          Finset.univ.image (fun j : Fin m => (ψ (S.1.1.orderEmbOfFin S.1.2 j) : Sym2 V)) := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, hE, E, Set.mem_image, Finset.mem_coe,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj' : j ∈ Set.range (S.1.1.orderEmbOfFin S.1.2) := by
            rw [range_orderEmbOfFin]
            exact hj
          obtain ⟨i, rfl⟩ := hj'
          exact ⟨i, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨S.1.1.orderEmbOfFin S.1.2 j,
            S.1.1.orderEmbOfFin_mem S.1.2 j, rfl⟩
      rw [heq', Finset.prod_image]
      · exact hprod.symm
      · intro j hj j' hj' h
        exact (S.1.1.orderEmbOfFin S.1.2).injective (hψinj h)
    rw [show e S = f S from Equiv.ofBijective_apply f hf S]
    have htw : treeWeight w (f S).1 = treeWeight w (fromEdgeSet (E S.1.1)) := by
      congr 1
    convert htw.trans (htreeWeight.trans hprod) using 1
    congr 1
  · intro a b hab
    rw [fromEdgeSet_adj] at hab
    obtain ⟨⟨j, _, hj⟩, -⟩ := hab
    rw [← mem_edgeSet, ← hj]
    exact (ψ j).2

end MatrixTree
