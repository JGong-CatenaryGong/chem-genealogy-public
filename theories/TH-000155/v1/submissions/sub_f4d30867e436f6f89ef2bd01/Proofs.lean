/-
  TH-000155 — Hermitian Operator Spectral Theorem
  Proofs module.

  This module proves the mathematical content of the theory card.

  ## General self-adjoint consequences (no dimension hypothesis)

  * `eigenpair_iff_mem_eigenspace`: eigenpairs are exactly non-zero elements
    of eigenspaces.
  * `eigenvalue_real`: every eigenvalue of a self-adjoint operator is real
    (Mathlib's `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`).
  * `eigenvectorsOrthogonal_of_isSymmetric`: eigenvectors belonging to
    distinct eigenvalues are orthogonal (Mathlib's
    `LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`).

  ## Finite dimension

  * `finiteDim_eigenvectorBasis`: a self-adjoint operator on a
    finite-dimensional inner-product space has a complete orthonormal basis
    of eigenvectors, and every vector expands in it.  This is Mathlib's
    `LinearMap.IsSymmetric.eigenvectorBasis` together with `sum_repr'`.
  * `finiteDim_spectral_theorem`: the conjunction of real spectrum,
    orthogonality and existence of the eigenbasis.
  * `eigenspace_hasOrthonormalBasis`: every eigenspace, degenerate or not,
    carries an orthonormal basis of eigenvectors (Gram–Schmidt /
    `stdOrthonormalBasis`).

  ## Compact self-adjoint operators on a Hilbert space

  * `compact_eigenspaces_dense`: the eigenspaces of a compact self-adjoint
    operator have dense span (the compact spectral theorem of Mathlib,
    `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`).
  * `eigenIndex` / `eigenHilbertBasis` / `eigenFamily`: choose a Hilbert
    basis of every eigenspace and collect the resulting vectors over all
    eigenvalues.
  * `eigenFamily_orthonormal`, `eigenFamily_span_orthogonal_eq_bot`: the
    collected family is orthonormal and its span has trivial orthogonal
    complement.
  * `compactEigenBasis`: hence a genuine `HilbertBasis` of the whole space
    consisting of eigenvectors.
  * `compact_hasHilbertEigenbasis`, `compact_spectral_theorem`: the compact
    form of the card's conclusion, including the expansion of an arbitrary
    vector as a convergent series in the eigenbasis.
  * `compact_eigenspace_finiteDimensional` and
    `compact_eigenspace_hasOrthonormalBasis`: non-zero eigenspaces of a
    compact self-adjoint operator are finite-dimensional and carry
    orthonormal eigenbases.

  理论卡 TH-000155 —— Hermitian 算符谱定理，证明模块。

  本模块证明理论卡的数学内容。

  ## 一般自伴推论（无维数假设）

  * `eigenpair_iff_mem_eigenspace`：本征对恰是本征子空间的非零元素。
  * `eigenvalue_real`：自伴算符的每个本征值都是实数（Mathlib 的
    `LinearMap.IsSymmetric.conj_eigenvalue_eq_self`）。
  * `eigenvectorsOrthogonal_of_isSymmetric`：不同本征值的本征矢量正交
    （Mathlib 的 `LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`）。

  ## 有限维

  * `finiteDim_eigenvectorBasis`：有限维内积空间上的自伴算符具有由本征矢量
    组成的完备正交归一基，且任意矢量按该基展开。这是 Mathlib 的
    `LinearMap.IsSymmetric.eigenvectorBasis` 与 `sum_repr'` 的组合。
  * `finiteDim_spectral_theorem`：实谱、正交性与本征基存在性的合取。
  * `eigenspace_hasOrthonormalBasis`：每个本征子空间（无论是否简并）都带有
    本征矢量组成的正交归一基（Gram–Schmidt / `stdOrthonormalBasis`）。

  ## Hilbert 空间上的紧自伴算符

  * `compact_eigenspaces_dense`：紧自伴算符的本征子空间张成稠密
    （Mathlib 的紧算符谱定理
    `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`）。
  * `eigenIndex` / `eigenHilbertBasis` / `eigenFamily`：为每个本征子空间选取
    Hilbert 基，并收集所有本征值对应的基矢量。
  * `eigenFamily_orthonormal`、`eigenFamily_span_orthogonal_eq_bot`：收集所得
    族是正交归一的，其张成的正交补平凡。
  * `compactEigenBasis`：因此得到全空间的一个由本征矢量组成的
    `HilbertBasis`。
  * `compact_hasHilbertEigenbasis`、`compact_spectral_theorem`：卡片结论的紧
    算符形式，包括任意矢量按本征基展开为收敛级数。
  * `compact_eigenspace_finiteDimensional` 与
    `compact_eigenspace_hasOrthonormalBasis`：紧自伴算符的非零本征子空间是
    有限维的，并带有正交归一本征基。
-/
import Definitions

set_option linter.style.haveILetI false

universe u v

namespace Hermitian

open Module

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-! ## General consequences of self-adjointness -/

/-- An eigenpair is exactly a non-zero element of the corresponding eigenspace.

  本征对恰是对应本征子空间的非零元素。 -/
theorem eigenpair_iff_mem_eigenspace {T : E →ₗ[𝕜] E} {μ : 𝕜} {v : E} :
    IsEigenpair T μ v ↔ v ∈ Module.End.eigenspace T μ ∧ v ≠ 0 := by
  rw [IsEigenpair, Module.End.mem_eigenspace_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Every eigenvalue of a self-adjoint operator is real.

  自伴算符的每个本征值都是实数。 -/
theorem eigenvalue_real (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue T μ) : ∃ r : ℝ, (r : 𝕜) = μ :=
  ⟨RCLike.re μ, RCLike.conj_eq_iff_re.mp (hT.conj_eigenvalue_eq_self hμ)⟩

/-- A self-adjoint operator has a real spectrum.

  自伴算符具有实谱。 -/
theorem hasRealSpectrum_of_isSymmetric (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) :
    HasRealSpectrum T :=
  fun _ hμ => eigenvalue_real T hT hμ

/-- Eigenvectors of a self-adjoint operator belonging to distinct eigenvalues
are orthogonal.

  自伴算符属于不同本征值的本征矢量彼此正交。 -/
theorem eigenvectorsOrthogonal_of_isSymmetric (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) :
    EigenvectorsOrthogonal T := by
  intro μ ν hμν v w hv hw
  have hv' : v ∈ Module.End.eigenspace T μ := (eigenpair_iff_mem_eigenspace.mp hv).1
  have hw' : w ∈ Module.End.eigenspace T ν := (eigenpair_iff_mem_eigenspace.mp hw).1
  exact hT.orthogonalFamily_eigenspaces hμν ⟨v, hv'⟩ ⟨w, hw'⟩

/-! ## Finite dimension -/

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

/-- A self-adjoint operator on a finite-dimensional inner-product space has a
complete orthonormal basis of eigenvectors, and every vector expands in it.

  有限维内积空间上的自伴算符具有由本征矢量组成的完备正交归一基，且任意
  矢量都按该基展开。 -/
theorem finiteDim_eigenvectorBasis (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) :
    HasOrthonormalEigenbasis T := by
  classical
  refine ⟨hT.eigenvectorBasis rfl, ?_, ?_⟩
  · intro i
    refine ⟨(hT.eigenvalues rfl i : 𝕜), ?_⟩
    exact ⟨(hT.eigenvectorBasis rfl).orthonormal.ne_zero i,
      hT.apply_eigenvectorBasis rfl i⟩
  · intro v
    exact (hT.eigenvectorBasis rfl).sum_repr' v

/-- Finite-dimensional spectral theorem: real eigenvalues, orthogonal
eigenvectors of distinct eigenvalues, and a complete orthonormal eigenbasis
with expansion.

  有限维谱定理：本征值均为实数、不同本征值的本征矢量正交，并存在完备
  正交归一本征基与相应展开。 -/
theorem finiteDim_spectral_theorem (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) :
    HasRealSpectrum T ∧ EigenvectorsOrthogonal T ∧ HasOrthonormalEigenbasis T :=
  ⟨hasRealSpectrum_of_isSymmetric T hT, eigenvectorsOrthogonal_of_isSymmetric T hT,
    finiteDim_eigenvectorBasis T hT⟩

/-- Every eigenspace, degenerate or not, carries an orthonormal basis of
eigenvectors of `T`.

  每个本征子空间（无论是否简并）都带有由 `T` 的本征矢量组成的正交归一基。 -/
theorem eigenspace_hasOrthonormalBasis (T : E →ₗ[𝕜] E) (μ : 𝕜) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 (Module.End.eigenspace T μ))) 𝕜
        (Module.End.eigenspace T μ),
      ∀ i, IsEigenpair T μ ((b i : Module.End.eigenspace T μ) : E) := by
  classical
  let b := stdOrthonormalBasis 𝕜 (Module.End.eigenspace T μ)
  refine ⟨b, fun i => ?_⟩
  have hne : ((b i : Module.End.eigenspace T μ) : E) ≠ 0 := by
    intro h0
    exact b.orthonormal.ne_zero i (Subtype.ext h0)
  exact ⟨hne, Module.End.mem_eigenspace_iff.mp (b i).2⟩

end FiniteDimensional

/-! ## Compact self-adjoint operators on a Hilbert space -/

/-- Every eigenvalue of a compact self-adjoint operator is real.

  紧自伴算符的每个本征值都是实数。 -/
theorem compact_eigenvalue_real (T : E →L[𝕜] E)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (T : Module.End 𝕜 E) μ) : ∃ r : ℝ, (r : 𝕜) = μ :=
  eigenvalue_real (T : E →ₗ[𝕜] E) hTsym hμ

/-- Eigenvectors of a compact self-adjoint operator belonging to distinct
eigenvalues are orthogonal.

  紧自伴算符属于不同本征值的本征矢量彼此正交。 -/
theorem compact_eigenvectorsOrthogonal (T : E →L[𝕜] E)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    EigenvectorsOrthogonal (T : E →ₗ[𝕜] E) :=
  eigenvectorsOrthogonal_of_isSymmetric (T : E →ₗ[𝕜] E) hTsym

section Compact

variable [CompleteSpace E]

/-- The eigenspaces of a compact self-adjoint operator have dense span.

  紧自伴算符的本征子空间张成稠密。 -/
theorem compact_eigenspaces_dense (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    (⨆ μ, Module.End.eigenspace (T : Module.End 𝕜 E) μ).topologicalClosure = ⊤ := by
  have h := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTsym
  rw [← Submodule.orthogonal_orthogonal_eq_closure, h]
  simp

/-- The compact self-adjoint spectral theorem: the eigenspaces have trivial
orthogonal complement.

  紧自伴谱定理：本征子空间的正交补平凡。 -/
theorem compact_iSup_eigenspaces_orthogonal_eq_bot (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    (⨆ μ, Module.End.eigenspace (T : Module.End 𝕜 E) μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTsym

/-- A chosen index set for a Hilbert basis of the `μ`-eigenspace.

  为 `μ` 本征子空间的 Hilbert 基选取的指标集。 -/
noncomputable def eigenIndex (T : E →L[𝕜] E) (μ : 𝕜) :
    Set ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ) :=
  Classical.choose (exists_hilbertBasis 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ))

/-- A chosen Hilbert basis of the `μ`-eigenspace.

  为 `μ` 本征子空间选取的 Hilbert 基。 -/
noncomputable def eigenHilbertBasis (T : E →L[𝕜] E) (μ : 𝕜) :
    HilbertBasis (eigenIndex T μ) 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ) :=
  Classical.choose (Classical.choose_spec
    (exists_hilbertBasis 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ)))

/-- The collected family of eigenvectors: for every eigenvalue `μ` and every
vector of the chosen Hilbert basis of its eigenspace, the corresponding
vector of `E`.

  收集得到的本征矢量族：对每个本征值 `μ` 及其本征子空间所选 Hilbert 基的
  每个基矢量，取其在 `E` 中的对应矢量。 -/
noncomputable def eigenFamily (T : E →L[𝕜] E) :
    (Σ μ : 𝕜, eigenIndex T μ) → E :=
  fun a =>
    ((eigenHilbertBasis T a.1) a.2 : ↥(Module.End.eigenspace (T : Module.End 𝕜 E) a.1))

/-- Every vector of the collected family is an eigenvector of `T`.

  收集族中的每个矢量都是 `T` 的本征矢量。 -/
theorem eigenFamily_isEigenpair (T : E →L[𝕜] E)
    (a : Σ μ : 𝕜, eigenIndex T μ) :
    ∃ μ : 𝕜, IsEigenpair (T : E →ₗ[𝕜] E) μ (eigenFamily T a) := by
  refine ⟨a.1, ?_, ?_⟩
  · intro h0
    have h1 : (eigenHilbertBasis T a.1) a.2 ≠ 0 :=
      (eigenHilbertBasis T a.1).orthonormal.ne_zero a.2
    exact h1 (Subtype.ext h0)
  · exact Module.End.mem_eigenspace_iff.mp ((eigenHilbertBasis T a.1) a.2).2

/-- The collected family is orthonormal.

  收集族是正交归一的。 -/
theorem eigenFamily_orthonormal (T : E →L[𝕜] E)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    Orthonormal 𝕜 (eigenFamily T) :=
  hTsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun μ => (eigenHilbertBasis T μ).orthonormal)

/-- Every eigenspace is contained in the closure of the span of the collected
eigenvector family.

  每个本征子空间都包含于收集本征族张成的闭包中。 -/
theorem eigenspace_le_closure_span_eigenFamily (T : E →L[𝕜] E) (μ : 𝕜) :
    Module.End.eigenspace (T : Module.End 𝕜 E) μ ≤
      (Submodule.span 𝕜 (Set.range (eigenFamily T))).topologicalClosure := by
  intro y hy
  let y' : Module.End.eigenspace (T : Module.End 𝕜 E) μ := ⟨y, hy⟩
  let b := eigenHilbertBasis T μ
  have hsum : HasSum (fun i => b.repr y' i • (b i : E)) y :=
    (Submodule.subtypeL (Module.End.eigenspace (T : Module.End 𝕜 E) μ)).hasSum
      (b.hasSum_repr y')
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall ?_)
  intro s
  refine sum_mem ?_
  rintro i -
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)

/-- The supremum of the eigenspaces is contained in the closure of the span
of the collected eigenvector family.

  本征子空间的上确界包含于收集本征族张成的闭包中。 -/
theorem iSup_eigenspaces_le_closure_span_eigenFamily (T : E →L[𝕜] E) :
    (⨆ μ, Module.End.eigenspace (T : Module.End 𝕜 E) μ) ≤
      (Submodule.span 𝕜 (Set.range (eigenFamily T))).topologicalClosure :=
  iSup_le fun μ => eigenspace_le_closure_span_eigenFamily T μ

/-- The span of the collected eigenvector family has trivial orthogonal
complement.

  收集本征族张成的正交补平凡。 -/
theorem eigenFamily_span_orthogonal_eq_bot (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    (Submodule.span 𝕜 (Set.range (eigenFamily T)))ᗮ = ⊥ := by
  have hle : (Submodule.span 𝕜 (Set.range (eigenFamily T)))ᗮ ≤ ⊥ := by
    calc (Submodule.span 𝕜 (Set.range (eigenFamily T)))ᗮ
        = (Submodule.span 𝕜 (Set.range (eigenFamily T))).topologicalClosureᗮ :=
          (Submodule.orthogonal_closure _).symm
      _ ≤ (⨆ μ, Module.End.eigenspace (T : Module.End 𝕜 E) μ)ᗮ :=
          Submodule.orthogonal_le (iSup_eigenspaces_le_closure_span_eigenFamily T)
      _ = ⊥ := compact_iSup_eigenspaces_orthogonal_eq_bot T hT hTsym
  exact le_antisymm hle bot_le

/-- A complete orthonormal basis of eigenvectors of a compact self-adjoint
operator, obtained from the collected eigenvector family and the compact
spectral theorem.

  紧自伴算符的完备正交归一本征基：由收集本征族与紧谱定理得到。 -/
noncomputable def compactEigenBasis (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    HilbertBasis (Σ μ : 𝕜, eigenIndex T μ) 𝕜 E :=
  HilbertBasis.mkOfOrthogonalEqBot (eigenFamily_orthonormal T hTsym)
    (eigenFamily_span_orthogonal_eq_bot T hT hTsym)

/-- The compact self-adjoint operator has a complete orthonormal basis of
eigenvectors in the Hilbert-space sense, and every vector is the sum of its
expansion in that basis.

  紧自伴算符在 Hilbert 空间意义下具有由本征矢量组成的完备正交归一基，且任意
  矢量都是它在该基下展开级数的和。 -/
theorem compact_hasHilbertEigenbasis (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    HasHilbertEigenbasis (T : E →ₗ[𝕜] E) := by
  classical
  refine ⟨Σ μ : 𝕜, eigenIndex T μ, compactEigenBasis T hT hTsym, ?_, ?_⟩
  · intro i
    have h := eigenFamily_isEigenpair T i
    simpa [compactEigenBasis, eigenFamily] using h
  · intro v
    have h := (compactEigenBasis T hT hTsym).hasSum_repr v
    simpa [compactEigenBasis, HilbertBasis.repr_apply_apply] using h

/-- Compact spectral theorem: real eigenvalues, orthogonal eigenvectors of
distinct eigenvalues, and a complete orthonormal Hilbert eigenbasis with
expansion.

  紧算符谱定理：本征值均为实数、不同本征值的本征矢量正交，并存在完备
  正交归一本征基与相应展开。 -/
theorem compact_spectral_theorem (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hTsym : (T : E →ₗ[𝕜] E).IsSymmetric) :
    HasRealSpectrum (T : E →ₗ[𝕜] E) ∧ EigenvectorsOrthogonal (T : E →ₗ[𝕜] E) ∧
      HasHilbertEigenbasis (T : E →ₗ[𝕜] E) :=
  ⟨hasRealSpectrum_of_isSymmetric (T : E →ₗ[𝕜] E) hTsym,
    compact_eigenvectorsOrthogonal T hTsym, compact_hasHilbertEigenbasis T hT hTsym⟩

/-- Non-zero eigenspaces of a compact self-adjoint operator are
finite-dimensional.

  紧自伴算符的非零本征子空间是有限维的。 -/
theorem compact_eigenspace_finiteDimensional (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ

/-- A non-zero eigenspace of a compact self-adjoint operator carries an
orthonormal basis of eigenvectors.

  紧自伴算符的非零本征子空间带有由本征矢量组成的正交归一基。 -/
theorem compact_eigenspace_hasOrthonormalBasis (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    ∃ b : OrthonormalBasis
        (Fin (Module.finrank 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ))) 𝕜
        ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ),
      ∀ i, IsEigenpair (T : E →ₗ[𝕜] E) μ
        ((b i : ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ)) : E) := by
  classical
  haveI : FiniteDimensional 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ) :=
    compact_eigenspace_finiteDimensional T hT hμ
  let b := stdOrthonormalBasis 𝕜 ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ)
  refine ⟨b, fun i => ?_⟩
  have hne : ((b i : ↥(Module.End.eigenspace (T : Module.End 𝕜 E) μ)) : E) ≠ 0 := by
    intro h0
    exact b.orthonormal.ne_zero i (Subtype.ext h0)
  exact ⟨hne, Module.End.mem_eigenspace_iff.mp (b i).2⟩

end Compact

end Hermitian
