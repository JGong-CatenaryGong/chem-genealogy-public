/-
Definitions for TH-000273: Adjacency Spectral Moments and Closed-Walk Enumeration.

For a finite undirected simple graph `G` on a vertex type `V`, the adjacency
matrix is the Mathlib matrix `G.adjMatrix ℝ`, whose `(u, v)` entry is `1` when
`u` and `v` are adjacent and `0` otherwise.  A length-`k` walk is a Mathlib
`G.Walk u v`; the number of length-`k` closed walks starting and ending at `v`
is `GRWALK.closedWalkCount G k v`, and the total number of length-`k` closed
walks counted as vertex sequences with an explicit starting vertex is
`GRWALK.totalClosedWalkCount G k`.  Multiplying by the starting vertex is
deliberate: a cyclic sequence `v_0, ..., v_k` with `v_0 = v_k` is counted once
for each position used as the starting vertex `v_0`, exactly as in the card.

Since the adjacency matrix is real symmetric, it is Hermitian; the real
eigenvalues counted with algebraic multiplicity are the `V`-indexed family
`GRWALK.adjacencyEigenvalues G`, and the `k`-th spectral moment is
`GRWALK.spectralMoment G k`.

本文件定义 TH-000273（邻接谱矩与闭途径计数）的形式化对象。对有限无向简单图
`G`，邻接矩阵取 Mathlib 的 `G.adjMatrix ℝ`，其 `(u, v)` 元在相邻时为 `1`，
否则为 `0`。长度 `k` 的途径是 Mathlib 的 `G.Walk u v`；从 `v` 出发并回到 `v`
的长度 `k` 闭途径数记为 `GRWALK.closedWalkCount G k v`，按顶点序列计数并带
明确起点的长度 `k` 闭途径总数记为 `GRWALK.totalClosedWalkCount G k`。闭途径
每次选择不同的起点 `v_0` 就按不同顶点序列计数，与卡片一致。

由于实邻接矩阵对称，它是 Hermitian 矩阵；按代数重数计数的实本征值由
`V`-索引族 `GRWALK.adjacencyEigenvalues G` 给出，第 `k` 个谱矩为
`GRWALK.spectralMoment G k`。
-/
import ChemLean.Kernel.Units
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum

open Matrix

namespace GRWALK

noncomputable section

/-- Dimension and reference convention for the adjacency spectral moments.
    The adjacency matrix entries, walk counts, trace and spectral moments are all
    dimensionless; the only reference is the graph itself.  The record reuses the
    shared kernel `ChemLean.Kernel.QuantityConvention`.

    邻接谱矩的量纲与参考约定：邻接矩阵元、途径计数、迹与谱矩均为无量纲，参考对象
    只有图本身。该记录复用共享内核的 `ChemLean.Kernel.QuantityConvention`。 -/
def momentConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "A, A^k, W_k, λ_r, Tr(A^k)"
    unit := "1 (dimensionless)"
    reference := "finite undirected simple graph with 0-1 adjacency matrix; real eigenvalues counted with multiplicity" }

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `walkCount G k u v` is the number of length-`k` walks from `u` to `v`,
    represented by Mathlib's inductive vertex-sequence type `G.Walk u v`.

    `walkCount G k u v` 是从 `u` 到 `v` 的长度 `k` 途径数，由 Mathlib 的归纳
    顶点序列类型 `G.Walk u v` 表示。 -/
def walkCount (k : ℕ) (u v : V) : ℕ :=
  Fintype.card {p : G.Walk u v // p.length = k}

/-- `closedWalkCount G k v` is the number of length-`k` closed walks starting
    and ending at `v`, counted with the explicit starting vertex `v`.

    `closedWalkCount G k v` 是从 `v` 出发并回到 `v` 的长度 `k` 闭途径数，按
    明确的起点 `v` 计数。 -/
def closedWalkCount (k : ℕ) (v : V) : ℕ :=
  walkCount G k v v

/-- `totalClosedWalkCount G k` is the total number `W_k` of length-`k` closed
    walks counted as vertex sequences with an explicit starting vertex.

    `totalClosedWalkCount G k` 是按顶点序列与明确起点计数的长度 `k` 闭途径总数
    `W_k`。 -/
def totalClosedWalkCount (k : ℕ) : ℕ :=
  ∑ v, closedWalkCount G k v

omit [Fintype V] [DecidableEq V] in
/-- The real adjacency matrix of a simple graph is Hermitian (symmetric).

    简单图的实邻接矩阵是 Hermitian（对称）矩阵。 -/
theorem adjacencyHermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact (SimpleGraph.isSymm_adjMatrix (G := G) (α := ℝ))

/-- The real eigenvalues of the adjacency matrix, indexed by the vertices and
    counted with algebraic multiplicity.  This is Mathlib's
    `Matrix.IsHermitian.eigenvalues` applied to the adjacency matrix.

    邻接矩阵的实本征值，按顶点索引并按代数重数计数。这是把 Mathlib 的
    `Matrix.IsHermitian.eigenvalues` 应用于邻接矩阵所得。 -/
def adjacencyEigenvalues : V → ℝ :=
  (adjacencyHermitian G).eigenvalues

/-- The `k`-th adjacency spectral moment `∑_r λ_r^k`.

    第 `k` 个邻接谱矩 `∑_r λ_r^k`。 -/
def spectralMoment (k : ℕ) : ℝ :=
  ∑ r, (adjacencyEigenvalues G r) ^ k

end

end GRWALK
