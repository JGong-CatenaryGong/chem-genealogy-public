import Proofs.Kernel

open Matrix SimpleGraph

namespace FIEDLER

/-- Reindexing `Fin.univ` by the involution `Fin.rev` preserves its underlying multiset. -/
lemma map_fin_rev_univ_val {n : ℕ} :
    Multiset.map (Fin.rev : Fin n → Fin n) Finset.univ.val = Finset.univ.val := by
  have hval := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm : Equiv.Perm (Fin n)))
  rw [Finset.map_val] at hval
  exact hval

/-- Eigenvalues indexed by `Fin (Fintype.card V)` have length `Fintype.card V`. -/
lemma eigenvaluesIncreasing_length {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) : (List.ofFn (eigenvaluesIncreasing hA)).length = Fintype.card V :=
  List.length_ofFn

/-- Increasing eigenvalues are monotone: `i ≤ j → λ_i ≤ λ_j` (`λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ`). -/
lemma eigenvaluesIncreasing_monotone {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) : Monotone (eigenvaluesIncreasing hA) := by
  intro i j hij
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Counted with multiplicity, `eigenvaluesIncreasing hA` is the multiset of roots of
the characteristic polynomial of `A`. -/
lemma eigenvaluesIncreasing_charpoly_roots {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Multiset.map (eigenvaluesIncreasing hA) Finset.univ.val = A.charpoly.roots := by
  have h := hA.roots_charpoly_eq_eigenvalues₀
  have h' : Multiset.map hA.eigenvalues₀ Finset.univ.val = A.charpoly.roots := by
    simpa using h.symm
  rw [← h']
  calc
    Multiset.map (eigenvaluesIncreasing hA) Finset.univ.val
        = Multiset.map (hA.eigenvalues₀ ∘ Fin.rev) Finset.univ.val := rfl
    _ = Multiset.map hA.eigenvalues₀ (Multiset.map Fin.rev Finset.univ.val) :=
          (Multiset.map_map _ _ _).symm
    _ = Multiset.map hA.eigenvalues₀ Finset.univ.val := by rw [map_fin_rev_univ_val]

/-- The list `[λ₁, …, λₙ]` has underlying multiset equal to `charpoly` roots. -/
lemma eigenvaluesIncreasing_list_multiset {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (↑(List.ofFn (eigenvaluesIncreasing hA)) : Multiset ℝ) = A.charpoly.roots := by
  rw [← Fin.univ_val_map]
  exact eigenvaluesIncreasing_charpoly_roots hA

/-- The list `[λ₁, …, λₙ]` is sorted nondecreasingly. -/
lemma eigenvaluesIncreasing_sortedLE {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) : (List.ofFn (eigenvaluesIncreasing hA)).SortedLE :=
  List.sortedLE_ofFn_iff.mpr (eigenvaluesIncreasing_monotone hA)

/-- Pairwise nondecreasing order `λ_i ≤ λ_j` for `i < j` positions in `[λ₁, …, λₙ]`. -/
lemma eigenvaluesIncreasing_pairwise_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (List.ofFn (eigenvaluesIncreasing hA)).Pairwise (· ≤ ·) :=
  List.sortedLE_iff_pairwise.mp (eigenvaluesIncreasing_sortedLE hA)

/-- `finrank` of the Euclidean-space kernel of `L` equals `finrank` of `LinearMap.ker (toLin' L)`. -/
lemma euclidean_ker_finrank_eq {V : Type*} [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin L)) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' L)) := by
  apply LinearEquiv.finrank_eq
  refine
    { toFun := fun x => ⟨WithLp.ofLp x.1, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          have hx : Matrix.toEuclideanLin L x.1 = 0 := LinearMap.mem_ker.mp x.2
          rw [Matrix.toLpLin_apply] at hx
          have h := congrArg WithLp.ofLp hx
          simpa using h⟩
      invFun := fun y => ⟨WithLp.toLp 2 y.1, by
          rw [LinearMap.mem_ker, Matrix.toLpLin_apply]
          have hy : Matrix.toLin' L y.1 = 0 := LinearMap.mem_ker.mp y.2
          rw [Matrix.toLin'_apply] at hy
          rw [hy]
          rfl⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl
      map_smul' := fun c x => Subtype.ext rfl }

section LapSpectrum

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Laplacian eigenvalues are monotone increasing. -/
lemma lapEigenvalue_monotone : Monotone (lapEigenvalue G) :=
  eigenvaluesIncreasing_monotone (G.isHermitian_lapMatrix ℝ)

/-- Pointwise `i ≤ j → λ_i ≤ λ_j`. -/
lemma lapEigenvalue_le_of_le {i j : Fin (Fintype.card V)} (hij : i ≤ j) :
    lapEigenvalue G i ≤ lapEigenvalue G j :=
  lapEigenvalue_monotone G hij

/-- Every Laplacian eigenvalue is nonnegative (from positive semidefiniteness). -/
lemma lapEigenvalue_nonneg (k : Fin (Fintype.card V)) : 0 ≤ lapEigenvalue G k := by
  have h := (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg
    ((Fintype.equivOfCardEq (Fintype.card_fin _)) (Fin.rev k))
  simpa [Matrix.IsHermitian.eigenvalues, lapEigenvalue, eigenvaluesIncreasing] using h

/-- `List.ofFn` of Laplacian eigenvalues is sorted nondecreasingly. -/
lemma lapEigenvalue_sortedLE : (List.ofFn (lapEigenvalue G)).SortedLE :=
  eigenvaluesIncreasing_sortedLE (G.isHermitian_lapMatrix ℝ)

/-- `List.ofFn` of Laplacian eigenvalues is pairwise nondecreasing. -/
lemma lapEigenvalue_pairwise_le : (List.ofFn (lapEigenvalue G)).Pairwise (· ≤ ·) :=
  eigenvaluesIncreasing_pairwise_le (G.isHermitian_lapMatrix ℝ)

/-- Laplacian eigenvalue list counted with multiplicity equals characteristic roots. -/
lemma lapEigenvalue_charpoly_roots :
    Multiset.map (lapEigenvalue G) Finset.univ.val = (laplacian G).charpoly.roots := by
  have h := eigenvaluesIncreasing_charpoly_roots (G.isHermitian_lapMatrix ℝ)
  rw [laplacian_eq_lapMatrix]
  exact h

/-- `↑(List.ofFn λ)` equals the multiset of characteristic polynomial roots. -/
lemma lapEigenvalue_list_multiset :
    (↑(List.ofFn (lapEigenvalue G)) : Multiset ℝ) = (laplacian G).charpoly.roots := by
  rw [laplacian_eq_lapMatrix]
  exact eigenvaluesIncreasing_list_multiset (G.isHermitian_lapMatrix ℝ)

/-- **Multiplicity of eigenvalue `0` equals `dim ker L`**: the number of indices `k` with
`λ_k = 0` (in the ordered eigenvalue list with multiplicity) equals the nullity. -/
lemma card_filter_lapEigenvalue_zero_eq_finrank_kernel :
    (Finset.univ.filter (fun k => lapEigenvalue G k = 0)).card = Module.finrank ℝ (kernelL G) := by
  classical
  have hc := (Matrix.isSymmetric_toEuclideanLin_iff (A := G.lapMatrix ℝ)).mpr
    (G.isHermitian_lapMatrix ℝ) |>.card_filter_eigenvalues_eq finrank_euclideanSpace 0
  have hstep1 : (Finset.univ.filter (fun i => (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i = 0)).card =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (laplacian G)) 0) := by
    rw [laplacian_eq_lapMatrix]
    exact hc
  rw [Module.End.eigenspace_zero] at hstep1
  have hfin : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (laplacian G))) =
      Module.finrank ℝ (kernelL G) := euclidean_ker_finrank_eq (laplacian G)
  rw [hfin] at hstep1
  rw [← hstep1]
  apply Finset.card_bij (fun k _ => Fin.rev k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [lapEigenvalue, eigenvaluesIncreasing] using hk
  · intro a _ b _ hab
    exact Fin.rev_injective hab
  · intro b hb
    refine ⟨Fin.rev b, ?_, Fin.rev_rev b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    simp [lapEigenvalue, eigenvaluesIncreasing, Fin.rev_rev, hb]

/-- Same multiplicity identity for subtype cardinality `Fintype.card {k // λ_k = 0}`. -/
lemma card_subtype_lapEigenvalue_zero_eq_finrank_kernel :
    Fintype.card {k : Fin (Fintype.card V) // lapEigenvalue G k = 0} =
      Module.finrank ℝ (kernelL G) := by
  classical
  rw [Fintype.card_subtype]
  exact card_filter_lapEigenvalue_zero_eq_finrank_kernel G

/-- Zero-eigenvalue multiplicity equals the number of connected components. -/
lemma card_filter_lapEigenvalue_zero_eq_components :
    (Finset.univ.filter (fun k => lapEigenvalue G k = 0)).card =
      Fintype.card G.ConnectedComponent := by
  rw [card_filter_lapEigenvalue_zero_eq_finrank_kernel, finrank_kernel_eq_card_components]

/-- Smallest eigenvalue `λ₁ = 0` whenever `|V| ≥ 1` (`n ≥ 1`). -/
lemma lapEigenvalue_min_eq_zero (hpos : 0 < Fintype.card V) : lapEigenvalue G ⟨0, hpos⟩ = 0 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hspec : (0 : ℝ) ∈ spectrum ℝ (G.lapMatrix ℝ) := G.zero_mem_spectrum_lapMatrix ℝ
  rw [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, hi⟩ := hspec
  have h0e : ∃ k₀ : Fin (Fintype.card V), lapEigenvalue G k₀ = 0 := by
    refine ⟨Fin.rev ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i), ?_⟩
    simp only [lapEigenvalue, eigenvaluesIncreasing, Fin.rev_rev]
    simpa [Matrix.IsHermitian.eigenvalues] using hi
  obtain ⟨k₀, hk₀⟩ := h0e
  apply le_antisymm
  · calc
      lapEigenvalue G ⟨0, hpos⟩ ≤ lapEigenvalue G k₀ :=
        lapEigenvalue_monotone G (by exact Nat.zero_le k₀.val)
      _ = 0 := hk₀
  · exact lapEigenvalue_nonneg G ⟨0, hpos⟩

/-- `G` is connected iff it has exactly one connected component (`Fintype.card`). -/
lemma connected_iff_card_components_eq_one :
    G.Connected ↔ Fintype.card G.ConnectedComponent = 1 := by
  classical
  constructor
  · intro hG
    have : Nonempty V := hG.nonempty
    have hsub : Subsingleton G.ConnectedComponent :=
      ⟨fun c d => ConnectedComponent.ind₂
        (fun u v => ConnectedComponent.sound (hG.preconnected u v)) c d⟩
    have : Subsingleton G.ConnectedComponent := hsub
    have hc : Nonempty G.ConnectedComponent := inferInstance
    obtain ⟨c₀⟩ := hc
    exact Fintype.card_eq_one_iff.mpr ⟨c₀, fun y => Subsingleton.elim y c₀⟩
  · intro hcard
    rw [Fintype.card_eq_one_iff] at hcard
    obtain ⟨c0, hc0⟩ := hcard
    have hv : ∃ v : V, G.connectedComponentMk v = c0 := by
      induction c0 using ConnectedComponent.ind with
      | _ v => exact ⟨v, rfl⟩
    obtain ⟨v0, _⟩ := hv
    have : Nonempty V := ⟨v0⟩
    refine ⟨?_⟩
    intro u w
    apply ConnectedComponent.exact
    rw [hc0 (G.connectedComponentMk u), hc0 (G.connectedComponentMk w)]

/-- **Fiedler's algebraic connectivity criterion**: for `n = |V| ≥ 2`, `G` is connected iff
its second smallest eigenvalue `λ₂` (index `1` in zero-based `Fin` indices) satisfies `λ₂ > 0`. -/
lemma fiedler_criterion (hn : 2 ≤ Fintype.card V) :
    G.Connected ↔ lapEigenvalue G ⟨1, by omega⟩ > 0 := by
  classical
  have hpos : 0 < Fintype.card V := by omega
  have h1 : (1 : ℕ) < Fintype.card V := by omega
  rw [connected_iff_card_components_eq_one, ← finrank_kernel_eq_card_components,
    ← card_filter_lapEigenvalue_zero_eq_finrank_kernel]
  have h0 : lapEigenvalue G ⟨0, hpos⟩ = 0 := lapEigenvalue_min_eq_zero G hpos
  constructor
  · intro hcard
    by_contra hnot
    have hle : lapEigenvalue G ⟨1, h1⟩ ≤ 0 := le_of_not_gt hnot
    have hzero1 : lapEigenvalue G ⟨1, h1⟩ = 0 := le_antisymm hle (lapEigenvalue_nonneg G ⟨1, h1⟩)
    have hne : (⟨0, hpos⟩ : Fin (Fintype.card V)) ≠ ⟨1, h1⟩ := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    have hsub : ({⟨0, hpos⟩, ⟨1, h1⟩} : Finset (Fin (Fintype.card V))) ⊆
        Finset.univ.filter (fun k => lapEigenvalue G k = 0) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with rfl | rfl
      · exact h0
      · exact hzero1
    have hcard2 : 2 ≤ (Finset.univ.filter (fun k => lapEigenvalue G k = 0)).card := by
      calc
        2 = ({⟨0, hpos⟩, ⟨1, h1⟩} : Finset (Fin (Fintype.card V))).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · intro h2
    have hset : Finset.univ.filter (fun k => lapEigenvalue G k = 0) = {⟨0, hpos⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        apply Fin.ext
        have hkv : (k : ℕ) = 0 ∨ (k : ℕ) ≥ 1 := by omega
        rcases hkv with h | h
        · exact h
        · exfalso
          have hle : lapEigenvalue G ⟨1, h1⟩ ≤ lapEigenvalue G k := lapEigenvalue_monotone G (by exact h)
          rw [hk] at hle
          linarith
      · rintro rfl
        exact h0
    rw [hset, Finset.card_singleton]

end LapSpectrum

section FinSpectrum

/-- Eigenvalue monotonicity for the `Fin n`-indexed eigenvalue function `lapEigenvalueFin`. -/
lemma lapEigenvalueFin_monotone {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Monotone (lapEigenvalueFin G) := by
  intro i j hij
  apply lapEigenvalue_le_of_le
  exact (Fin.cast_le_cast (Fintype.card_fin n).symm).mpr hij

/-- Nonnegativity of `lapEigenvalueFin`. -/
lemma lapEigenvalueFin_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : Fin n) :
    0 ≤ lapEigenvalueFin G k :=
  lapEigenvalue_nonneg G _

/-- `λ₁ = 0` in the `Fin n` indexing when `n ≥ 1`. -/
lemma lapEigenvalueFin_lambda1_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) : lapEigenvalueFin G ⟨0, by omega⟩ = 0 := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hpos : 0 < Fintype.card (Fin n) := by omega
  have h := lapEigenvalue_min_eq_zero G hpos
  have hidx : (⟨0, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm =
      (⟨0, hpos⟩ : Fin (Fintype.card (Fin n))) := by
    apply Fin.ext
    simp
  rw [lapEigenvalueFin, hidx]
  exact h

/-- Fiedler criterion in the `Fin n` indexing with `λ₂ = lapEigenvalueFin G ⟨1, _⟩`. -/
lemma fiedler_criterion_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) : G.Connected ↔ lapEigenvalueFin G ⟨1, by omega⟩ > 0 := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : 2 ≤ Fintype.card (Fin n) := by omega
  have h := fiedler_criterion G hn'
  have hidx : (⟨1, by omega⟩ : Fin n).cast (Fintype.card_fin n).symm =
      (⟨1, by omega⟩ : Fin (Fintype.card (Fin n))) := by
    apply Fin.ext
    simp
  rw [lapEigenvalueFin, hidx]
  exact h

end FinSpectrum

end FIEDLER
