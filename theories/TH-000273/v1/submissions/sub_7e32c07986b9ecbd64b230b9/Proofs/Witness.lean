/-
Non-vacuity and concrete witness checks for TH-000273.

The graph `GRWALK.Witness.edgeGraph` is the complete graph on two vertices
`Fin 2`, i.e. a single edge with adjacency matrix
`!![0, 1; 1, 0]`.  For `k = 2` the `k`-th adjacency power is the identity,
`Tr(A^2) = 2`, there are exactly two length-2 closed walks as vertex sequences
(with the explicit starting vertex), and the theorem's spectral moment is also
`2`.  These computations check that the main identity is non-vacuous and that
the closed-walk count includes the two starting vertices separately.

`GRWALK.Witness.edgeGraph` 是两顶点集 `Fin 2` 上的完全图，即只有一条边的图，其
邻接矩阵为 `!![0, 1; 1, 0]`。对 `k = 2`，邻接矩阵的二次幂是单位矩阵，
`Tr(A^2) = 2`；按带明确起点的顶点序列计数的长度 2 闭途径恰有两条；定理中的谱矩
也为 `2`。这些计算检查主恒等式非空，且闭途径计数把两个起点分别计数。
-/
import Definitions
import Statements

open Matrix

namespace GRWALK.Witness

noncomputable section

/-- The complete graph on two vertices, i.e. a single edge. -/
abbrev edgeGraph : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)

/-- The adjacency matrix of `edgeGraph` is `!![0, 1; 1, 0]`. -/
theorem adjMatrix_edgeGraph :
    edgeGraph.adjMatrix ℝ = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix, edgeGraph]

/-- The square of the adjacency matrix of `edgeGraph` is the identity. -/
theorem sq_adjMatrix_edgeGraph :
    edgeGraph.adjMatrix ℝ ^ 2 = 1 := by
  rw [adjMatrix_edgeGraph]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, pow_two, Fin.sum_univ_two, Matrix.one_apply]

/-- For `edgeGraph`, `Tr(A^2) = 2`. -/
theorem trace_pow_two_edgeGraph :
    Matrix.trace (edgeGraph.adjMatrix ℝ ^ 2) = 2 := by
  rw [sq_adjMatrix_edgeGraph]
  simp [Matrix.trace]

/-- A length-2 closed walk from `0` in `edgeGraph` is exactly the walk `0-1-0`. -/
theorem closedWalkCount_zero_two :
    closedWalkCount edgeGraph 2 (0 : Fin 2) = 1 := by
  decide

/-- A length-2 closed walk from `1` in `edgeGraph` is exactly the walk `1-0-1`. -/
theorem closedWalkCount_one_two :
    closedWalkCount edgeGraph 2 (1 : Fin 2) = 1 := by
  decide

/-- The total number of length-2 closed walks in `edgeGraph` is `2`. -/
theorem totalClosedWalkCount_two :
    totalClosedWalkCount edgeGraph 2 = 2 := by
  decide

/-- The spectral moment of `edgeGraph` at `k = 2` equals `2`. -/
theorem spectralMoment_two :
    spectralMoment edgeGraph 2 = 2 := by
  rw [← trace_adjMatrix_pow_eq_spectralMoment]
  exact trace_pow_two_edgeGraph

/-- The main theorem instance at `edgeGraph` and `k = 2`. -/
theorem main_theorem_instance :
    (∀ v : Fin 2,
      (edgeGraph.adjMatrix ℝ ^ 2) v v = (closedWalkCount edgeGraph 2 v : ℝ)) ∧
    (Matrix.trace (edgeGraph.adjMatrix ℝ ^ 2) =
      (totalClosedWalkCount edgeGraph 2 : ℝ)) ∧
    (Matrix.trace (edgeGraph.adjMatrix ℝ ^ 2) = spectralMoment edgeGraph 2) := by
  have h := spectral_moment_identity (G := edgeGraph) 2 (by norm_num)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The numeric content of the main theorem instance at `edgeGraph`, `k = 2`:
    both diagonal entries of `A^2` are `1`, the trace is `2`, the total
    closed-walk count is `2`, and the spectral moment is `2`.

    `edgeGraph` 上 `k = 2` 的主定理数值内容：`A^2` 的两个对角元都是 `1`，迹为
    `2`，闭途径总数为 `2`，谱矩为 `2`。 -/
theorem main_theorem_instance_values :
    (edgeGraph.adjMatrix ℝ ^ 2) (0 : Fin 2) 0 = 1 ∧
    (edgeGraph.adjMatrix ℝ ^ 2) (1 : Fin 2) 1 = 1 ∧
    Matrix.trace (edgeGraph.adjMatrix ℝ ^ 2) = 2 ∧
    totalClosedWalkCount edgeGraph 2 = 2 ∧
    spectralMoment edgeGraph 2 = 2 := by
  refine ⟨?_, ?_, trace_pow_two_edgeGraph, totalClosedWalkCount_two,
    spectralMoment_two⟩
  · rw [sq_adjMatrix_edgeGraph]
    simp
  · rw [sq_adjMatrix_edgeGraph]
    simp

end

end GRWALK.Witness
