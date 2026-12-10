/-
  Public interface definitions for TH-000147.

  The underlying weighted Laplacian and weighted spanning-tree sum are defined in
  `Proofs.Weighted`; this file exposes the unweighted count, reduced Laplacian,
  and the ascending Laplacian eigenvalue enumeration used by the main statements.
-/
import Proofs.Corollaries
import Mathlib.Analysis.Matrix.PosDef

namespace MatrixTree

open SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of spanning trees, represented as a natural number. -/
noncomputable def spanningTreeCount (G : SimpleGraph V) : ℕ :=
  Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree}

/-- Principal Laplacian cofactor obtained by deleting the row and column of `v`. -/
noncomputable def reducedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Matrix {u // u ≠ v} {u // u ≠ v} ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

/-- Ascending enumeration of the real Laplacian eigenvalues.  Mathlib's
`eigenvalues₀` is antitone, hence reversing its index gives ascending order. -/
noncomputable def lapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  fun i => (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.rev i)

lemma lapEigenvalues_zero_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) :
    lapEigenvalues G ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ = 0 := by
  classical
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  letI : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt hcard⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  let hH := G.isHermitian_lapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  letI : Nonempty V := hG.nonempty
  have hnonneg : ∀ i, 0 ≤ hH.eigenvalues₀ i := by
    intro i
    have h := (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg (e i)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h
  have hzero : ∃ i, hH.eigenvalues₀ i = 0 := by
    have hs : 0 ∈ spectrum ℝ (G.lapMatrix ℝ) := G.zero_mem_spectrum_lapMatrix ℝ
    rw [hH.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨i, hi⟩ := hs
    exact ⟨e.symm i, by simpa [Matrix.IsHermitian.eigenvalues, e] using hi⟩
  obtain ⟨i, hi⟩ := hzero
  have hle : hH.eigenvalues₀ (Fin.cast hk.symm (Fin.last k)) ≤ hH.eigenvalues₀ i := by
    apply hH.eigenvalues₀_antitone
    rw [Fin.le_iff_val_le_val]
    simp only [Fin.val_cast, Fin.val_last]
    have := i.isLt
    omega
  have hlast : hH.eigenvalues₀ (Fin.cast hk.symm (Fin.last k)) = 0 := by
    apply le_antisymm
    · simpa [hi] using hle
    · exact hnonneg _
  have hidx : Fin.rev (0 : Fin (Fintype.card V)) = Fin.cast hk.symm (Fin.last k) := by
    apply Fin.ext
    simp [Fin.rev, Fin.val_cast, Fin.val_last, hk, Nat.sub_add_cancel hcard]
  simpa [lapEigenvalues, hidx] using hlast

end MatrixTree
