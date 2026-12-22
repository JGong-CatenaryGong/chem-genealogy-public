import Proofs.Spectrum

open Matrix SimpleGraph

namespace FIEDLER

/-- The path witness graph `0 - 1 - 2` is connected. -/
lemma witnessPathGraph_connected : witnessPathGraph.Connected := by
  have r01 : witnessPathGraph.Reachable 0 1 := (show witnessPathGraph.Adj 0 1 by decide).reachable
  have r10 : witnessPathGraph.Reachable 1 0 := r01.symm
  have r12 : witnessPathGraph.Reachable 1 2 := (show witnessPathGraph.Adj 1 2 by decide).reachable
  have r21 : witnessPathGraph.Reachable 2 1 := r12.symm
  have r02 : witnessPathGraph.Reachable 0 2 := r01.trans r12
  have r20 : witnessPathGraph.Reachable 2 0 := r02.symm
  refine ⟨?_⟩
  intro u v
  fin_cases u <;> fin_cases v <;>
    first
      | exact SimpleGraph.Reachable.refl _
      | exact r01 | exact r10 | exact r12 | exact r21 | exact r02 | exact r20

/-- The path witness graph `0 - 1 - 2` is not complete (vertices `0` and `2` are nonadjacent). -/
lemma witnessPathGraph_not_complete : ¬ (∀ i j : Fin 3, i ≠ j → witnessPathGraph.Adj i j) := by
  intro h
  have h02 := h 0 2 (by decide)
  exact absurd h02 (by decide)

/-- The single-edge-plus-isolated-vertex witness graph is disconnected (`0` cannot reach `2`). -/
lemma witnessDisconnectedGraph_not_connected : ¬ witnessDisconnectedGraph.Connected := by
  have hstep : ∀ a b : Fin 3, witnessDisconnectedGraph.Adj a b → (a = 0 ∨ a = 1 ↔ b = 0 ∨ b = 1) := by
    decide
  have hinv : ∀ u v : Fin 3, witnessDisconnectedGraph.Reachable u v →
      (u = 0 ∨ u = 1 ↔ v = 0 ∨ v = 1) := by
    rintro u v ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hab _ ih => exact (hstep _ _ hab).trans ih
  intro hG
  have h02 := hinv 0 2 (hG.preconnected 0 2)
  simp at h02

/-- The quadratic form of `witnessPathGraph` at `(1, 0, 0)` evaluates to `1`. -/
lemma witnessPathGraph_quadraticForm_at_point : quadraticForm witnessPathGraph witnessPointVec = 1 := by
  have h := witnessPathGraph.lapMatrix_toLinearMap₂' ℝ witnessPointVec
  rw [Matrix.toLinearMap₂'_apply'] at h
  rw [quadraticForm, laplacian_eq_lapMatrix, h]
  norm_num [Fin.sum_univ_three, witnessPointVec, witnessPathGraph]

/-- Non-triviality check 1: a concrete non-complete connected 3-vertex graph satisfies all
hypotheses of `fiedler_main` and yields `λ₁ = 0`, `λ₂ > 0`, and `dim ker L = 1`. -/
theorem witness_path3_connected_nontrivial :
    witnessPathGraph.Connected ∧
    lapEigenvalue witnessPathGraph ⟨0, by simp⟩ = 0 ∧
    lapEigenvalue witnessPathGraph ⟨1, by simp⟩ > 0 ∧
    Module.finrank ℝ (kernelL witnessPathGraph) = 1 ∧
    ¬ (∀ i j : Fin 3, i ≠ j → witnessPathGraph.Adj i j) := by
  have hc := witnessPathGraph_connected
  have hpos : 0 < Fintype.card (Fin 3) := by simp
  have h2 : 2 ≤ Fintype.card (Fin 3) := by simp
  have h0 := lapEigenvalue_min_eq_zero witnessPathGraph hpos
  have h2pos := (fiedler_criterion witnessPathGraph h2).mp hc
  have hfin : Module.finrank ℝ (kernelL witnessPathGraph) = 1 := by
    rw [finrank_kernel_eq_card_components]
    exact (connected_iff_card_components_eq_one witnessPathGraph).mp hc
  exact ⟨hc, h0, h2pos, hfin, witnessPathGraph_not_complete⟩

/-- Non-triviality check 2: a concrete disconnected 3-vertex graph (two components) has
`λ₁ = 0` and `λ₂ = 0` and is not connected, so the converse direction of Fiedler's criterion
and the positive `λ₂` bound are non-vacuously sharp. -/
theorem witness_disconnected_lambda2_zero :
    ¬ witnessDisconnectedGraph.Connected ∧
    lapEigenvalue witnessDisconnectedGraph ⟨0, by simp⟩ = 0 ∧
    lapEigenvalue witnessDisconnectedGraph ⟨1, by simp⟩ = 0 := by
  have hnc := witnessDisconnectedGraph_not_connected
  have hpos : 0 < Fintype.card (Fin 3) := by simp
  have h1 : (1 : ℕ) < Fintype.card (Fin 3) := by simp
  have h2 : 2 ≤ Fintype.card (Fin 3) := by simp
  have h0 := lapEigenvalue_min_eq_zero witnessDisconnectedGraph hpos
  have hnot2 : ¬ (lapEigenvalue witnessDisconnectedGraph ⟨1, h1⟩ > 0) :=
    fun hp => hnc ((fiedler_criterion witnessDisconnectedGraph h2).mpr hp)
  have h1zero : lapEigenvalue witnessDisconnectedGraph ⟨1, h1⟩ = 0 :=
    le_antisymm (le_of_not_gt hnot2) (lapEigenvalue_nonneg witnessDisconnectedGraph ⟨1, h1⟩)
  exact ⟨hnc, h0, h1zero⟩

/-- Non-triviality check 3: the quadratic form evaluates to a nonzero number `1` on a
nonconstant vector, which therefore lies outside `ker L` while still satisfying `0 ≤ xᵀLx`. -/
theorem witness_quadraticForm_nontrivial :
    quadraticForm witnessPathGraph witnessPointVec = 1 ∧
    0 ≤ quadraticForm witnessPathGraph witnessPointVec ∧
    witnessPointVec ∉ kernelL witnessPathGraph ∧
    (∃ u v : Fin 3, witnessPointVec u ≠ witnessPointVec v) := by
  have hval := witnessPathGraph_quadraticForm_at_point
  have hnn := quadraticForm_nonneg witnessPathGraph witnessPointVec
  have hnotker : witnessPointVec ∉ kernelL witnessPathGraph := by
    intro hmem
    have hmul := (mem_kernelL witnessPathGraph).mp hmem
    have hzero : quadraticForm witnessPathGraph witnessPointVec = 0 := by
      rw [quadraticForm, hmul]
      simp
    rw [hval] at hzero
    norm_num at hzero
  have hnonconst : ∃ u v : Fin 3, witnessPointVec u ≠ witnessPointVec v :=
    ⟨0, 1, by norm_num [witnessPointVec]⟩
  exact ⟨hval, hnn, hnotker, hnonconst⟩

end FIEDLER
