import Definitions

namespace MatrixTree

open SimpleGraph Matrix Finset
open Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma coeff_one_prod_X_sub_C_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (r : ι) (ha : a r = 0) :
    (∏ i, (X - C (a i))).coeff 1 =
      (-1 : ℝ) ^ (Fintype.card ι - 1) * ∏ i ∈ Finset.univ.erase r, a i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun i => X - C (a i)) (Finset.mem_univ r)]
  rw [ha]
  simp only [map_zero, sub_zero]
  rw [coeff_X_mul, coeff_zero_prod]
  have hc : ∀ i ∈ Finset.univ.erase r, (X - C (a i)).coeff 0 = -a i := by
    intro i _
    simp [coeff_X, coeff_C]
  rw [Finset.prod_congr rfl hc, Finset.prod_neg,
    Finset.card_erase_of_mem (Finset.mem_univ r)]
  simp

lemma principalMinor_erase (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.lapMatrix ℝ).submatrix
      (Subtype.val : (Finset.univ.erase v) → V)
      (Subtype.val : (Finset.univ.erase v) → V)).det = (reducedLaplacian G v).det := by
  classical
  let e : {u : V // u ≠ v} ≃ (Finset.univ.erase v) :=
    { toFun := fun u => ⟨u.1, by simp [u.2]⟩
      invFun := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
      left_inv := fun u => rfl
      right_inv := fun u => rfl }
  have h := det_submatrix_equiv_self e
    ((G.lapMatrix ℝ).submatrix
      (Subtype.val : (Finset.univ.erase v) → V)
      (Subtype.val : (Finset.univ.erase v) → V))
  rw [← h]
  rfl

lemma sum_principal_minors_pred (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    (∑ s ∈ Finset.univ.powersetCard (Fintype.card V - 1),
      ((G.lapMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det) =
      (Fintype.card V : ℝ) * (reducedLaplacian G (Classical.choice hG.nonempty)).det := by
  classical
  let v₀ := Classical.choice hG.nonempty
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  calc
    (∑ s ∈ Finset.univ.powersetCard (Fintype.card V - 1),
        ((G.lapMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det) =
        ∑ v : V, ((G.lapMatrix ℝ).submatrix
          (Subtype.val : (Finset.univ.erase v) → V)
          (Subtype.val : (Finset.univ.erase v) → V)).det := by
      symm
      refine Finset.sum_bij (fun v _ => Finset.univ.erase v) ?_ ?_ ?_ ?_
      · intro v _
        simp [Finset.mem_powersetCard, hcard]
      · intro v _ w _ h
        exact (Finset.erase_inj Finset.univ (Finset.mem_univ v)).mp h
      · intro s hs
        have hs' := Finset.mem_powersetCard.mp hs
        have hnon : (Finset.univ \ s).Nonempty := by
          by_contra h
          have hempty : Finset.univ \ s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
          rw [hempty] at hc
          simp only [Finset.card_empty, zero_add, Finset.card_univ] at hc
          omega
        obtain ⟨v, hv⟩ := hnon
        have hv' : v ∉ s := by simpa using hv
        refine ⟨v, Finset.mem_univ v, ?_⟩
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          exact Finset.mem_erase.mpr
            ⟨show x ≠ v from fun hxv => hv' (hxv ▸ hx), Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ v), hs'.2, Finset.card_univ]
      · intro v _
        rfl
    _ = ∑ v : V, (reducedLaplacian G v).det := by
      apply Finset.sum_congr rfl
      intro v _
      exact principalMinor_erase G v
    _ = (Fintype.card V : ℝ) * (reducedLaplacian G v₀).det := by
      calc
        (∑ v : V, (reducedLaplacian G v).det) =
            ∑ _v : V, (spanningTreeCount G : ℝ) := by
          apply Finset.sum_congr rfl
          intro v _
          exact (matrix_tree_real G v).symm
        _ = (Fintype.card V : ℝ) * (reducedLaplacian G v₀).det := by
          have hv : (reducedLaplacian G v₀).det = (spanningTreeCount G : ℝ) := by
            simpa [spanningTreeCount, reducedLaplacian] using (matrix_tree_real G v₀).symm
          rw [hv]
          simp

/-- **Spectral Matrix–Tree theorem.**  For a connected simple graph, the
spanning-tree count is the product of the nonzero Laplacian eigenvalues divided
by the number of vertices. -/
theorem matrix_tree_spectral (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    (spanningTreeCount G : ℝ) =
      (1 / (Fintype.card V : ℝ)) *
        ∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ : Fin (Fintype.card V)),
          lapEigenvalues G i := by
  classical
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  letI : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt hcard⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  let hH := G.isHermitian_lapMatrix ℝ
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  have hchar : (G.lapMatrix ℝ).charpoly = ∏ i : Fin (Fintype.card V),
      (X - C (lapEigenvalues G i)) := by
    rw [hH.charpoly_eq]
    calc
      (∏ i : V, (X - C (hH.eigenvalues i : ℝ))) =
          ∏ i : Fin (Fintype.card V), (X - C (hH.eigenvalues₀ i)) := by
        apply Finset.prod_equiv e
        · intro v
          simp
        · intro v _
          rfl
      _ = ∏ i : Fin (Fintype.card V), (X - C (lapEigenvalues G i)) := by
        apply Finset.prod_equiv Fin.revPerm
        · intro i
          simp
        · intro i _
          simp only [lapEigenvalues]
          have hi : Fin.rev (Fin.revPerm i) = i := by
            change Fin.rev (Fin.rev i) = i
            exact Fin.rev_rev i
          rw [hi]
  have hzero : lapEigenvalues G (0 : Fin (Fintype.card V)) = 0 :=
    lapEigenvalues_zero_of_connected G hG
  have hcoeff_prod : (G.lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ) ^ (Fintype.card V - 1) *
        ∏ i ∈ Finset.univ.erase (0 : Fin (Fintype.card V)), lapEigenvalues G i := by
    rw [hchar]
    have h := coeff_one_prod_X_sub_C_of_zero (lapEigenvalues G) 0 hzero
    simpa using h
  have hcoeff_minors : (G.lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ) ^ (Fintype.card V - 1) *
        ∑ s ∈ Finset.univ.powersetCard (Fintype.card V - 1),
          ((G.lapMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det := by
    have h := Matrix.charpoly_coeff_eq_sum_minors (G.lapMatrix ℝ) (Fintype.card V - 1)
      (Nat.sub_le _ _)
    simpa [Nat.sub_sub_self hcard] using h
  have hsign : (-1 : ℝ) ^ (Fintype.card V - 1) ≠ 0 := by positivity
  have hprod : (∏ i ∈ Finset.univ.erase (0 : Fin (Fintype.card V)), lapEigenvalues G i) =
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card V - 1),
        ((G.lapMatrix ℝ).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det := by
    apply mul_left_cancel₀ hsign
    rw [← hcoeff_prod, ← hcoeff_minors]
  change (spanningTreeCount G : ℝ) = (1 / (Fintype.card V : ℝ)) *
    ∏ i ∈ Finset.univ.erase (0 : Fin (Fintype.card V)), lapEigenvalues G i
  rw [hprod, sum_principal_minors_pred G hG]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hcard
  change (spanningTreeCount G : ℝ) = 1 / (Fintype.card V : ℝ) *
    ((Fintype.card V : ℝ) * (reducedLaplacian G (Classical.choice hG.nonempty)).det)
  have hv : (reducedLaplacian G (Classical.choice hG.nonempty)).det =
      (spanningTreeCount G : ℝ) := by
    simpa [spanningTreeCount, reducedLaplacian] using
      (matrix_tree_real G (Classical.choice hG.nonempty)).symm
  rw [hv]
  field_simp

end MatrixTree
