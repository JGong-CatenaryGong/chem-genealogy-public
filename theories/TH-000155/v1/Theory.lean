/-
  TH-000155 — Hermitian Operator Spectral Theorem
  Root module.

  The theory card states: for a self-adjoint operator `A` on a
  finite-dimensional complex inner-product space, or a compact self-adjoint
  operator on a separable Hilbert space, every eigenvalue is real, eigenvectors
  belonging to distinct eigenvalues are orthogonal, and a complete orthonormal
  basis of eigenvectors exists so that every vector expands in that basis;
  degenerate eigenspaces can also be assigned orthonormal bases.  Unbounded
  differential operators need explicit self-adjoint domains and may have
  continuous spectra, so the compact/finite-dimensional conclusion is not
  asserted for every Hermitian operator.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model: eigenpairs `IsEigenpair`, the real
    spectrum predicate `HasRealSpectrum`, orthogonal eigenvector predicate
    `EigenvectorsOrthogonal`, the finite-dimensional eigenbasis predicate
    `HasOrthonormalEigenbasis`, the Hilbert-space eigenbasis predicate
    `HasHilbertEigenbasis`, and the compact self-adjoint operator predicate
    `IsCompactSelfAdjoint` with its exposed projections.
  * `Proofs.lean` proves the mathematics: the eigenvalues of a self-adjoint
    operator are real and eigenvectors of distinct eigenvalues are orthogonal
    in general; in finite dimension the spectral theorem provides a complete
    orthonormal eigenbasis (`finiteDim_spectral_theorem`) and every eigenspace
    has an orthonormal basis (`eigenspace_hasOrthonormalBasis`); for compact
    self-adjoint operators the eigenspaces are dense, and collecting Hilbert
    bases of all eigenspaces produces a `HilbertBasis` of the whole space
    consisting of eigenvectors (`compact_spectral_theorem`), including the
    expansion of every vector as a convergent series.
  * `Statements.lean` states the card-level results over `ℂ`
    (`hermitian_spectral_theorem_finiteDim`,
    `hermitian_spectral_theorem_compact`), the degenerate-eigenspace
    statements, the concrete self-adjoint operator `diag(1, -1)` on `ℂ²` with
    its eigenpairs, orthogonality and capstone instance, and the
    non-self-adjoint counterexample `not_hasRealSpectrum_smul_id_I` showing
    that the real-spectrum conclusion genuinely needs self-adjointness.
  * `Theory.lean` (this file) imports the modules as the entry point.

  理论卡 TH-000155 —— Hermitian 算符谱定理，根模块。

  理论卡陈述：设 `A` 为有限维复内积空间上的自伴算符，或为可分 Hilbert 空间
  上的紧自伴算符，则 `A` 的每个本征值均为实数，属于不同本征值的本征矢量
  彼此正交，且存在由本征矢量组成的完备正交归一基，任意矢量可按该基展开；
  简并本征子空间也可选取正交归一基。无界微分算符须显式给出自伴定义域并可能
  具有连续谱，因此不将上述紧/有限维结论断言于任意 Hermitian 算符。

  工件组织如下。

  * `Definitions.lean` 固定模型：本征对 `IsEigenpair`、实谱谓词
    `HasRealSpectrum`、本征矢量正交谓词 `EigenvectorsOrthogonal`、有限维
    本征基谓词 `HasOrthonormalEigenbasis`、Hilbert 空间本征基谓词
    `HasHilbertEigenbasis`，以及紧自伴算符谓词 `IsCompactSelfAdjoint` 及其
    导出的投影。
  * `Proofs.lean` 证明数学内容：一般情形下自伴算符的本征值为实数、不同本征值
    的本征矢量正交；有限维谱定理给出完备正交归一本征基
    （`finiteDim_spectral_theorem`），每个本征子空间都有正交归一基
    （`eigenspace_hasOrthonormalBasis`）；紧自伴算符的本征子空间稠密，把各
    本征子空间的 Hilbert 基收集起来即得全空间的、由本征矢量组成的
    `HilbertBasis`（`compact_spectral_theorem`），并包含任意矢量展开为收敛
    级数。
  * `Statements.lean` 陈述卡片级的复情形结果
    （`hermitian_spectral_theorem_finiteDim`、
    `hermitian_spectral_theorem_compact`）、简并本征子空间陈述、`ℂ²` 上具体
    自伴算符 `diag(1, -1)` 的本征对、正交性与总定理实例，以及非自伴反例
    `not_hasRealSpectrum_smul_id_I`——说明实谱结论确实需要自伴性。
  * `Theory.lean`（本文件）作为入口 import 上述模块。
-/
import Statements
