import Definitions
import Statements
import Proofs

/-!
# Adjacency Spectral Moments and Closed-Walk Enumeration (TH-000273)

This artifact formalizes the exact finite-matrix identity connecting the
spectral moments of the adjacency matrix of a finite undirected simple graph
with the enumeration of closed walks.

Main objects (namespace `GRWALK`):

* `GRWALK.walkCount`: the number of length-`k` walks from `u` to `v`, using
  Mathlib's vertex-sequence type `SimpleGraph.Walk`.
* `GRWALK.closedWalkCount`: the number of length-`k` closed walks starting and
  ending at `v`.
* `GRWALK.totalClosedWalkCount`: the total number `W_k` of length-`k` closed
  walks counted as vertex sequences with an explicit starting vertex.
* `GRWALK.adjacencyHermitian`: the adjacency matrix `G.adjMatrix ℝ` is real
  symmetric, hence Hermitian.
* `GRWALK.adjacencyEigenvalues`: the real eigenvalues of the adjacency matrix,
  indexed by `V` and counted with algebraic multiplicity.
* `GRWALK.spectralMoment`: the `k`-th spectral moment `∑_r λ_r^k`.

Main results (namespace `GRWALK`):

* `GRWALK.spectral_moment_identity`: for every finite undirected simple graph
  `G` and every positive integer `k`,
  `(A^k) v v` counts length-`k` closed walks from `v` back to `v`,
  `Tr(A^k) = W_k`, and `Tr(A^k) = ∑_r λ_r^k`.
* `GRWALK.adjMatrix_pow_apply_eq_walkCount`,
  `GRWALK.adjMatrix_pow_diag_eq_closedWalkCount`,
  `GRWALK.sum_diag_adjMatrix_pow_eq_totalClosedWalkCount`,
  `GRWALK.trace_adjMatrix_pow_eq_totalClosedWalkCount`: the walk-counting
  identities.
* `GRWALK.trace_pow_eq_sum_eigenvalues` and
  `GRWALK.trace_adjMatrix_pow_eq_spectralMoment`: the spectral-moment identity.
* `GRWALK.charpoly_roots_eq_adjacencyEigenvalues`: the eigenvalue list is
  exactly the multiset of roots of the characteristic polynomial.
* `GRWALK.Witness.*`: a two-vertex, `k = 2` non-vacuity witness with
  `Tr(A^2) = W_2 = 2`.

The formalization is conditional only on finiteness of the vertex type and
decidability of equality and adjacency; it uses no physical or additional
mathematical premise.  Closed walks may repeat vertices and edges and are not
simple cycles.  The artifact makes no claim that finitely many moments
determine a graph up to isomorphism or that cospectral graphs are isomorphic.

本工件形式化有限无向简单图邻接矩阵的谱矩与闭途径计数的精确有限矩阵恒等式。

主要对象（命名空间 `GRWALK`）：

* `GRWALK.walkCount`：从 `u` 到 `v` 的长度 `k` 途径数，使用 Mathlib 的顶点
  序列类型 `SimpleGraph.Walk`；`GRWALK.closedWalkCount`：从 `v` 回到 `v` 的
  长度 `k` 闭途径数；`GRWALK.totalClosedWalkCount`：按顶点序列与明确起点计数的
  长度 `k` 闭途径总数 `W_k`。
* `GRWALK.adjacencyHermitian`：邻接矩阵 `G.adjMatrix ℝ` 实对称因而
  Hermitian；`GRWALK.adjacencyEigenvalues`：按 `V` 索引并按代数重数计数的实
  本征值；`GRWALK.spectralMoment`：第 `k` 个谱矩 `∑_r λ_r^k`。

主要结果（命名空间 `GRWALK`）：

* `GRWALK.spectral_moment_identity`：对所有有限无向简单图 `G` 与正整数 `k`，
  `(A^k) v v` 计数从 `v` 回到 `v` 的长度 `k` 闭途径，`Tr(A^k) = W_k`，且
  `Tr(A^k) = ∑_r λ_r^k`。
* `GRWALK.adjMatrix_pow_apply_eq_walkCount`、
  `GRWALK.adjMatrix_pow_diag_eq_closedWalkCount`、
  `GRWALK.sum_diag_adjMatrix_pow_eq_totalClosedWalkCount`、
  `GRWALK.trace_adjMatrix_pow_eq_totalClosedWalkCount`：途径计数恒等式。
* `GRWALK.trace_pow_eq_sum_eigenvalues` 与
  `GRWALK.trace_adjMatrix_pow_eq_spectralMoment`：谱矩恒等式。
* `GRWALK.charpoly_roots_eq_adjacencyEigenvalues`：本征值列表恰是特征多项式
  在实数域上的根多重集。
* `GRWALK.Witness.*`：两顶点、`k = 2` 的非空见证，`Tr(A^2) = W_2 = 2`。

形式化只以顶点集有限以及相等与邻接可判定为条件，不使用物理前提或额外数学前提。
闭途径允许重复顶点和边，不同于简单环。本工件不声称有限个谱矩确定图的同构类型，
也不声称同谱图必然同构。
-/
