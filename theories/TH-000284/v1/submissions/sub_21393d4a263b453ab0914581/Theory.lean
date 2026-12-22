import Definitions
import Proofs
import Statements

/-!
# Fiedler Laplacian Quadratic Form and Algebraic Connectivity (TH-000284)

This artifact formalizes Fiedler's Laplacian quadratic form and algebraic connectivity
theory for a finite undirected simple graph `G : SimpleGraph V` with unit edge weights and
unnormalized Laplacian `L = D - A`.

Using Mathlib's `SimpleGraph.lapMatrix` (`D - A`) and `Matrix.IsHermitian.eigenvalues₀`
(reindexed by `Fin.rev` so eigenvalues increase: `λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ`, counted with
multiplicity as the characteristic-polynomial roots), we prove in `FIEDLER.fiedler_main`:

1. `xᵀ L x = ∑_{{u,v} ∈ E} (x_u - x_v)^2 ≥ 0` for all real vectors `x`;
2. the all-ones vector belongs to `ker L` and `λ₁ = 0` (for `n = |V| ≥ 1`);
3. `x ∈ ker L` iff `x` is constant on each connected component, and `dim ker L` equals
   the number of connected components (equivalently, zero-eigenvalue multiplicity);
4. Fiedler's criterion: `G.Connected ↔ λ₂ > 0` (for `n ≥ 2`).

Concrete 3-vertex witnesses in `Proofs/Witness.lean` verify non-vacuity and non-degeneracy
on a non-complete connected path and on a disconnected graph with `λ₂ = 0`.

## 中文说明

本工件对单位边权、非归一化 Laplacian `L = D - A` 的有限无向简单图 `G` 形式化 Fiedler
二次型与代数连通性理论。本征值按非降序 `λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ` 计入重数排列（与特征多项式
根的多重集一致）。主定理 `FIEDLER.fiedler_main` 同时给出：`xᵀ L x = ∑_{{u,v} ∈ E}
(x_u - x_v)^2 ≥ 0`；全一向量属于 `ker L` 且 `λ₁ = 0`（当 `n ≥ 1`）；`x ∈ ker L` 当且
仅当 `x` 在每个连通分量上为常数，且 `dim ker L` 等于连通分量数；当 `n ≥ 2` 时，
`G` 连通当且仅当 `λ₂ > 0`。本结论不外推至有向图、带符号权重或归一化 Laplacian，也不
包含数值连通性界或图同构断言。
-/
