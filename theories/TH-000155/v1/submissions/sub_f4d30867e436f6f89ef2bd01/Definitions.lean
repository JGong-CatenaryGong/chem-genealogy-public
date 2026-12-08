/-
  TH-000155 — Hermitian Operator Spectral Theorem
  Definitions module.

  This module fixes the formal model of the theory card and exports the
  vocabulary used by `Proofs.lean` and `Statements.lean`.

  * The ambient setting is a complex (more generally `RCLike`) inner-product
    space `E`.  An operator is a linear map `T : E →ₗ[𝕜] E`; self-adjointness
    is Mathlib's `LinearMap.IsSymmetric T`, i.e.
    `∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫`.  In finite dimension and for bounded
    operators this is exactly the Hermitian/self-adjoint condition of the
    card; unbounded differential operators with their domains are *not*
    part of this model and are recorded in `report.json` and in the
    `limitations` fields.
  * `IsEigenpair T μ v` is the card's eigenvalue equation
    `T v = μ • v` together with `v ≠ 0`.  The non-zero condition is what
    makes `v` an eigenvector rather than an arbitrary kernel element.
  * `HasRealSpectrum T` says every eigenvalue of `T` is real, i.e. every
    `μ` with a non-zero eigenvector satisfies `μ = (r : 𝕜)` for some real
    number `r`.
  * `EigenvectorsOrthogonal T` is the card's orthogonality statement:
    eigenvectors belonging to distinct eigenvalues are orthogonal.
  * `HasOrthonormalEigenbasis T` is the finite-dimensional form of the
    card's completeness statement: there is an orthonormal basis of `E`
    indexed by `Fin (finrank 𝕜 E)` all of whose vectors are eigenvectors,
    and every vector expands in that basis.
  * `HasHilbertEigenbasis T` is the infinite-dimensional (compact) form:
    there is a `HilbertBasis` of the whole space all of whose vectors are
    eigenvectors; every vector is the sum of its expansion in that basis.
  * `IsCompactSelfAdjoint T` packages the card's compact self-adjoint
    hypothesis for a continuous linear operator: compactness of the
    operator together with self-adjointness.

  理论卡 TH-000155 —— Hermitian 算符谱定理，定义模块。

  本模块固定理论卡的形式化模型，并给出 `Proofs.lean` 与 `Statements.lean`
  所使用的词汇。

  * 背景空间是复（更一般地 `RCLike`）内积空间 `E`。算符是线性映射
    `T : E →ₗ[𝕜] E`；自伴性采用 Mathlib 的 `LinearMap.IsSymmetric T`，即
    `∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫`。在有限维与有界算符情形，这恰好是卡片中的
    Hermitian/自伴条件；无界微分算符及其定义域不属于本模型，相关边界记录在
    `report.json` 的 `limitations` 字段中。
  * `IsEigenpair T μ v` 是卡片的本征方程 `T v = μ • v` 加上 `v ≠ 0`。非零条件
    正是“本征矢量”区别于任意核元素的地方。
  * `HasRealSpectrum T` 表示 `T` 的每个本征值都是实数，即凡存在非零本征矢量的
    `μ` 都满足 `μ = (r : 𝕜)`，其中 `r : ℝ`。
  * `EigenvectorsOrthogonal T` 是卡片的正交性陈述：属于不同本征值的本征矢量
    彼此正交。
  * `HasOrthonormalEigenbasis T` 是卡片完备性陈述的有限维形式：存在以
    `Fin (finrank 𝕜 E)` 为指标、由本征矢量组成的正交归一基，且任意矢量都按该基
    展开。
  * `HasHilbertEigenbasis T` 是无穷维（紧算符）形式：存在全空间的一个
    `HilbertBasis`，其每个基矢量都是本征矢量；任意矢量都是它在该基下展开级数
    的和。
  * `IsCompactSelfAdjoint T` 把卡片中紧自伴假设打包为连续线性算符的紧性加
    自伴性。
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.l2Space

universe u v

namespace Hermitian

open Module

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An eigenpair of `T`: a non-zero vector `v` with `T v = μ • v`.

  算符 `T` 的一个本征对：非零矢量 `v` 满足 `T v = μ • v`。 -/
def IsEigenpair (T : E →ₗ[𝕜] E) (μ : 𝕜) (v : E) : Prop :=
  v ≠ 0 ∧ T v = μ • v

/-- Every eigenvalue of `T` is real.

  算符 `T` 的每个本征值都是实数。 -/
def HasRealSpectrum (T : E →ₗ[𝕜] E) : Prop :=
  ∀ μ : 𝕜, Module.End.HasEigenvalue T μ → ∃ r : ℝ, (r : 𝕜) = μ

/-- Eigenvectors of `T` belonging to distinct eigenvalues are orthogonal.

  算符 `T` 属于不同本征值的本征矢量彼此正交。 -/
def EigenvectorsOrthogonal (T : E →ₗ[𝕜] E) : Prop :=
  ∀ (μ ν : 𝕜), μ ≠ ν → ∀ v w : E,
    IsEigenpair T μ v → IsEigenpair T ν w → inner 𝕜 v w = 0

/-- `T` has a complete orthonormal basis of eigenvectors: an orthonormal
basis indexed by `Fin (finrank 𝕜 E)`, all of whose vectors are eigenvectors,
such that every vector expands in that basis (the finite-dimensional form of
the spectral theorem).

  `T` 具有由本征矢量组成的完备正交归一基：以 `Fin (finrank 𝕜 E)` 为指标的
  正交归一基，其全部基矢量都是本征矢量，且任意矢量都按该基展开（谱定理的
  有限维形式）。 -/
def HasOrthonormalEigenbasis (T : E →ₗ[𝕜] E) : Prop :=
  ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
    (∀ i, ∃ μ : 𝕜, IsEigenpair T μ (b i)) ∧
      ∀ v : E, ∑ i, inner 𝕜 (b i) v • b i = v

/-- `T` has a complete orthonormal basis of eigenvectors in the Hilbert-space
sense: a `HilbertBasis` of the whole space all of whose vectors are
eigenvectors of `T`, and every vector is the sum of its expansion in that
basis.

  `T` 在 Hilbert 空间意义下具有由本征矢量组成的完备正交归一基：全空间的
  一个 `HilbertBasis`，其每个基矢量都是 `T` 的本征矢量，且任意矢量都是它在
  该基下展开级数的和。 -/
def HasHilbertEigenbasis (T : E →ₗ[𝕜] E) : Prop :=
  ∃ (ι : Type (max u v)) (b : HilbertBasis ι 𝕜 E),
    (∀ i, ∃ μ : 𝕜, IsEigenpair T μ (b i)) ∧
      ∀ v : E, HasSum (fun i => inner 𝕜 (b i) v • b i) v

/-- A compact self-adjoint continuous linear operator on a Hilbert space.

  Hilbert 空间上的紧自伴连续线性算符。 -/
def IsCompactSelfAdjoint (T : E →L[𝕜] E) : Prop :=
  IsCompactOperator T ∧ (T : E →ₗ[𝕜] E).IsSymmetric

/-- The self-adjointness field of `IsCompactSelfAdjoint`, exposed as a
projection so that the structure is never used to hide an assumption.

  `IsCompactSelfAdjoint` 的自伴性字段：以投影形式导出，保证假设不被结构体
  隐藏。 -/
theorem IsCompactSelfAdjoint.isSymmetric {T : E →L[𝕜] E}
    (h : IsCompactSelfAdjoint T) : (T : E →ₗ[𝕜] E).IsSymmetric :=
  h.2

/-- The compactness field of `IsCompactSelfAdjoint`, exposed as a projection.

  `IsCompactSelfAdjoint` 的紧性字段：以投影形式导出。 -/
theorem IsCompactSelfAdjoint.isCompactOperator {T : E →L[𝕜] E}
    (h : IsCompactSelfAdjoint T) : IsCompactOperator T :=
  h.1

end Hermitian
