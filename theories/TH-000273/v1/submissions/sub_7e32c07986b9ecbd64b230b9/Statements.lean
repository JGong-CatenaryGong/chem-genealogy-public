/-
Statements and proofs for TH-000273: Adjacency Spectral Moments and
Closed-Walk Enumeration.

The main declaration `GRWALK.spectral_moment_identity` states, for every finite
undirected simple graph `G` and every positive integer `k`:

* each diagonal entry `(A^k) v v` is the number of length-`k` closed walks from
  `v` back to `v`;
* the sum of the diagonal entries equals the total number `W_k` of length-`k`
  closed walks counted as vertex sequences with an explicit starting vertex;
* the trace of `A^k` equals that same total `W_k`;
* the trace of `A^k` equals the sum `∑_r λ_r^k` of the `k`-th powers of the
  real eigenvalues counted with algebraic multiplicity.

The walk-counting input is the Mathlib theorem
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`; the spectral input is the
real spectral theorem used to prove `GRWALK.trace_pow_eq_sum_eigenvalues`.
No premise beyond finiteness of the vertex type and decidability of the graph
is used; neither is a physical assumption.  The closed walks counted here may
repeat vertices and edges and are not simple cycles.

本文件给出 TH-000273（邻接谱矩与闭途径计数）的主定理及其证明。主声明
`GRWALK.spectral_moment_identity` 对所有有限无向简单图 `G` 与正整数 `k` 断言：

* 每个对角元 `(A^k) v v` 等于从 `v` 回到 `v` 的长度 `k` 闭途径数；
* 对角元之和等于按顶点序列与明确起点计数的长度 `k` 闭途径总数 `W_k`；
* `A^k` 的迹等于同一个总数 `W_k`；
* `A^k` 的迹等于按代数重数计数的实本征值 `λ_r` 的 `k` 次幂之和 `∑_r λ_r^k`。

途径计数的输入是 Mathlib 定理 `SimpleGraph.adjMatrix_pow_apply_eq_card_walk`；
谱的输入是用于证明 `GRWALK.trace_pow_eq_sum_eigenvalues` 的实谱定理。除顶点集
有限与图可判定外，不需要任何额外前提，也不使用物理假设。这里计数的闭途径允许
重复顶点和边，不同于简单环。
-/
import Definitions
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix Unitary
open scoped BigOperators

namespace GRWALK

noncomputable section

/-! ### General spectral lemma -/

/-- **Trace of a power of a Hermitian matrix.**  For a real Hermitian matrix
    `A` and every `k`, `Tr(A^k)` equals the sum of the `k`-th powers of its real
    eigenvalues counted with multiplicity.  The proof uses the real spectral
    theorem: `A` is unitarily conjugate to the diagonal matrix of its
    eigenvalues, conjugation preserves powers, and the trace is invariant under
    conjugation.

    **Hermitian 矩阵幂的迹。** 对实 Hermitian 矩阵 `A` 与任意 `k`，`Tr(A^k)` 等于
    其按重数计数的实本征值的 `k` 次幂之和。证明使用实谱定理：`A` 酉相似于其
    本征值的对角矩阵，酉相似保持幂，而迹在相似变换下不变。 -/
theorem trace_pow_eq_sum_eigenvalues {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace (A ^ k) = ∑ i, (hA.eigenvalues i) ^ k := by
  classical
  let U : Matrix.unitaryGroup W ℝ := hA.eigenvectorUnitary
  let D : Matrix W W ℝ := diagonal (fun i => (hA.eigenvalues i : ℝ))
  have hspec : A = conjStarAlgAut ℝ (Matrix W W ℝ) U D := hA.spectral_theorem
  have hpow : A ^ k = (U : Matrix W W ℝ) * D ^ k * star (U : Matrix W W ℝ) := by
    calc A ^ k = (conjStarAlgAut ℝ (Matrix W W ℝ) U D) ^ k := by rw [hspec]
      _ = (conjStarAlgAut ℝ (Matrix W W ℝ) U) (D ^ k) := by rw [← map_pow]
      _ = (U : Matrix W W ℝ) * D ^ k * star (U : Matrix W W ℝ) := by
        simp [conjStarAlgAut_apply]
  rw [hpow]
  trans (D ^ k).trace
  · rw [trace_mul_cycle]
    simp
  · rw [diagonal_pow, trace_diagonal]
    rfl

/-! ### Walk-counting identities -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Entry formula for powers of the adjacency matrix.**  Every entry
    `(A^k) u v` equals the number of length-`k` walks from `u` to `v`.
    This is Mathlib's `SimpleGraph.adjMatrix_pow_apply_eq_card_walk` rewritten
    through the local definition `GRWALK.walkCount`.

    **邻接矩阵幂的元公式。** 每个元 `(A^k) u v` 等于从 `u` 到 `v` 的长度 `k`
    途径数。这是 Mathlib 定理 `SimpleGraph.adjMatrix_pow_apply_eq_card_walk`
    通过本地定义 `GRWALK.walkCount` 的改写。 -/
theorem adjMatrix_pow_apply_eq_walkCount (k : ℕ) (u v : V) :
    (G.adjMatrix ℝ ^ k) u v = (walkCount G k u v : ℝ) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  rfl

/-- **Diagonal entries count closed walks based at the vertex.**  For every
    vertex `v`, `(A^k) v v` is the number of length-`k` closed walks starting
    and ending at `v`.

    **对角元计数以顶点为基的闭途径。** 对每个顶点 `v`，`(A^k) v v` 等于从 `v`
    出发并回到 `v` 的长度 `k` 闭途径数。 -/
theorem adjMatrix_pow_diag_eq_closedWalkCount (k : ℕ) (v : V) :
    (G.adjMatrix ℝ ^ k) v v = (closedWalkCount G k v : ℝ) := by
  rw [adjMatrix_pow_apply_eq_walkCount]
  rfl

/-- **Sum of diagonal entries equals the total closed-walk count.**  The sum
    `∑_v (A^k) v v` equals the total number `W_k` of length-`k` closed walks
    counted as vertex sequences with an explicit starting vertex.

    **对角元之和等于闭途径总数。** `∑_v (A^k) v v` 等于按顶点序列与明确起点
    计数的长度 `k` 闭途径总数 `W_k`。 -/
theorem sum_diag_adjMatrix_pow_eq_totalClosedWalkCount (k : ℕ) :
    (∑ v : V, (G.adjMatrix ℝ ^ k) v v) = (totalClosedWalkCount G k : ℝ) := by
  calc (∑ v : V, (G.adjMatrix ℝ ^ k) v v)
      = ∑ v : V, (walkCount G k v v : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
        rfl
    _ = (∑ v : V, walkCount G k v v : ℕ) := by push_cast; rfl
    _ = (totalClosedWalkCount G k : ℝ) := by rfl

/-- **The trace is the total closed-walk count.**  For every `k`,
    `Tr(A^k) = W_k`.

    **迹等于闭途径总数。** 对任意 `k`，`Tr(A^k) = W_k`。 -/
theorem trace_adjMatrix_pow_eq_totalClosedWalkCount (k : ℕ) :
    Matrix.trace (G.adjMatrix ℝ ^ k) = (totalClosedWalkCount G k : ℝ) := by
  calc Matrix.trace (G.adjMatrix ℝ ^ k)
      = ∑ v : V, (G.adjMatrix ℝ ^ k) v v := by simp [Matrix.trace]
    _ = (totalClosedWalkCount G k : ℝ) :=
        sum_diag_adjMatrix_pow_eq_totalClosedWalkCount G k

/-! ### Spectral moment identities -/

/-- **Eigenvalues of the adjacency matrix are real and counted with
    multiplicity.**  The roots of the characteristic polynomial of `A`, as a
    multiset over `ℝ`, are exactly the indexed eigenvalues
    `GRWALK.adjacencyEigenvalues G`.  This records the "counted with
    multiplicity" clause of the card and that no nonreal eigenvalue is lost.

    **邻接矩阵的本征值为实数并按重数计数。** `A` 的特征多项式在 `ℝ` 上的根多重集
    恰为带指标的 `GRWALK.adjacencyEigenvalues G`。这记录了卡片中“按重数计数”
    的条款，且没有遗漏非实本征值。 -/
theorem charpoly_roots_eq_adjacencyEigenvalues :
    (G.adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun r => adjacencyEigenvalues G r) Finset.univ.val := by
  have h := (adjacencyHermitian G).roots_charpoly_eq_eigenvalues
  simpa [adjacencyEigenvalues, adjacencyHermitian] using h

/-- **The adjacency eigenvalues lie in the real spectrum.**

    邻接矩阵的本征值位于实谱中。 -/
theorem adjacencyEigenvalues_mem_spectrum (v : V) :
    adjacencyEigenvalues G v ∈ spectrum ℝ (G.adjMatrix ℝ) :=
  (adjacencyHermitian G).eigenvalues_mem_spectrum_real v

/-- **Trace of a power equals the spectral moment.**  For every `k`,
    `Tr(A^k) = ∑_r λ_r^k`.  This is
    `GRWALK.trace_pow_eq_sum_eigenvalues` instantiated at the Hermitian
    adjacency matrix.

    **幂的迹等于谱矩。** 对任意 `k`，`Tr(A^k) = ∑_r λ_r^k`。这是把
    `GRWALK.trace_pow_eq_sum_eigenvalues` 应用于 Hermitian 邻接矩阵。 -/
theorem trace_adjMatrix_pow_eq_spectralMoment (k : ℕ) :
    Matrix.trace (G.adjMatrix ℝ ^ k) = spectralMoment G k := by
  have h := trace_pow_eq_sum_eigenvalues (G.adjMatrix ℝ) (adjacencyHermitian G) k
  simpa [spectralMoment, adjacencyEigenvalues] using h

/-! ### Main theorem -/

/-- **Adjacency spectral moments count closed walks (main theorem).**  For a
    finite undirected simple graph `G` and a positive integer `k`:

    1. `(A^k) v v` equals the number of length-`k` closed walks starting and
       ending at `v`;
    2. `∑_v (A^k) v v` equals the total number `W_k` of length-`k` closed walks
       counted as vertex sequences;
    3. `Tr(A^k) = W_k`;
    4. `Tr(A^k) = ∑_r λ_r^k`, where `λ_r` are the real eigenvalues of `A`
       counted with algebraic multiplicity.

    The theorem concerns all finite unweighted undirected simple graphs; closed
    walks may repeat vertices and edges.  It makes no claim about determining a
    graph from finitely many moments, about cospectral graphs being isomorphic,
    or about simple cycles.

    **邻接谱矩计数闭途径（主定理）。** 对有限无向简单图 `G` 与正整数 `k`：

    1. `(A^k) v v` 等于从 `v` 出发并回到 `v` 的长度 `k` 闭途径数；
    2. `∑_v (A^k) v v` 等于按顶点序列计数的长度 `k` 闭途径总数 `W_k`；
    3. `Tr(A^k) = W_k`；
    4. `Tr(A^k) = ∑_r λ_r^k`，其中 `λ_r` 为 `A` 按代数重数计数的实本征值。

    定理适用于所有有限无权重无向简单图；闭途径允许重复顶点和边。它不声称由有限
    个谱矩确定图的同构类型，不声称同谱图必然同构，也不涉及简单环。 -/
theorem spectral_moment_identity (k : ℕ) (_hk : 0 < k) :
    (∀ v : V, (G.adjMatrix ℝ ^ k) v v = (closedWalkCount G k v : ℝ)) ∧
    ((∑ v : V, (G.adjMatrix ℝ ^ k) v v) = (totalClosedWalkCount G k : ℝ)) ∧
    (Matrix.trace (G.adjMatrix ℝ ^ k) = (totalClosedWalkCount G k : ℝ)) ∧
    (Matrix.trace (G.adjMatrix ℝ ^ k) = spectralMoment G k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact adjMatrix_pow_diag_eq_closedWalkCount G k v
  · exact sum_diag_adjMatrix_pow_eq_totalClosedWalkCount G k
  · exact trace_adjMatrix_pow_eq_totalClosedWalkCount G k
  · exact trace_adjMatrix_pow_eq_spectralMoment G k

end

end GRWALK
