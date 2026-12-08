/-
  TH-000155 — Hermitian Operator Spectral Theorem
  Statements module: the card-level results, their concrete instances and
  non-triviality / necessity checks.

  The card is stated for a complex inner-product space.  The two capstones
  below are therefore stated over `ℂ`:

  * `hermitian_spectral_theorem_finiteDim`: for a self-adjoint operator on a
    finite-dimensional complex inner-product space, every eigenvalue is real,
    eigenvectors of distinct eigenvalues are orthogonal, and there is a
    complete orthonormal basis of eigenvectors in which every vector expands.
  * `hermitian_spectral_theorem_compact`: the same three conclusions for a
    compact self-adjoint operator on a separable Hilbert space, with the
    eigenbasis supplied by a `HilbertBasis` and expansion as a convergent
    series.

  The remaining declarations are instances and checks:

  * `diag2` is the diagonal operator `diag(1, -1)` on `ℂ²`.  It is
    self-adjoint (`diag2_isSymmetric`), has eigenvalues `1` and `-1`
    (`diag2_eigenpair_one`, `diag2_eigenpair_negOne`), the corresponding
    eigenvectors are orthogonal (`diag2_eigenvectors_orthogonal`), and the
    capstone applies to it (`diag2_spectral`).  The dimension is exactly two
    (`diag2_dim_two`), so the eigenbasis is a genuine two-element basis.
  * `not_hasRealSpectrum_smul_id_I`: multiplication by the imaginary unit on
    `ℂ` is not self-adjoint and has the non-real eigenvalue `I`, showing that
    the real-spectrum conclusion genuinely uses self-adjointness.

  理论卡 TH-000155 —— Hermitian 算符谱定理，陈述模块：卡片级结果、具体实例
  以及非平凡性/必要性检查。

  卡片针对复内积空间陈述。下面两个总定理因此直接以 `ℂ` 表述：

  * `hermitian_spectral_theorem_finiteDim`：有限维复内积空间上的自伴算符，
    其每个本征值都是实数、不同本征值的本征矢量正交，并存在完备正交归一
    本征基，任意矢量按该基展开。
  * `hermitian_spectral_theorem_compact`：可分 Hilbert 空间上的紧自伴算符
    满足同样的三条结论，其中本征基由 `HilbertBasis` 给出，展开为收敛级数。

  其余声明是实例与检查：

  * `diag2` 是 `ℂ²` 上的对角算符 `diag(1, -1)`。它是自伴的
    （`diag2_isSymmetric`），本征值为 `1` 与 `-1`（`diag2_eigenpair_one`、
    `diag2_eigenpair_negOne`），对应本征矢量正交
    （`diag2_eigenvectors_orthogonal`），且总定理适用于它（`diag2_spectral`）。
    其维数恰为 2（`diag2_dim_two`），故本征基确实是含两个元素的基。
  * `not_hasRealSpectrum_smul_id_I`：`ℂ` 上乘以虚数单位 `I` 的算符不是自伴的，
    且具有非实本征值 `I`，说明实谱结论确实需要自伴性。
-/
import Proofs
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.Bases

namespace Hermitian

open Module

/-! ## Card-level capstones over `ℂ` -/

/-- **Finite-dimensional Hermitian spectral theorem** (complex case).

  Let `T` be a self-adjoint operator on a finite-dimensional complex
  inner-product space.  Then (1) every eigenvalue of `T` is real, (2)
  eigenvectors belonging to distinct eigenvalues are orthogonal, and (3)
  there is a complete orthonormal basis of `E` consisting of eigenvectors of
  `T`, so every vector expands in that basis.

  有限维 Hermitian 谱定理（复情形）。

  设 `T` 是有限维复内积空间上的自伴算符。则 (1) `T` 的每个本征值都是实数；
  (2) 属于不同本征值的本征矢量正交；(3) 存在由 `T` 的本征矢量组成的 `E` 的
  完备正交归一基，故任意矢量都按该基展开。 -/
theorem hermitian_spectral_theorem_finiteDim
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) :
    HasRealSpectrum T ∧ EigenvectorsOrthogonal T ∧ HasOrthonormalEigenbasis T :=
  finiteDim_spectral_theorem T hT

/-- **Compact Hermitian spectral theorem** (separable Hilbert-space case).

  Let `T` be a compact self-adjoint operator on a separable Hilbert space `E`.
  Then (1) every eigenvalue of `T` is real, (2) eigenvectors belonging to
  distinct eigenvalues are orthogonal, and (3) there is a complete orthonormal
  basis of `E` consisting of eigenvectors of `T`; every vector is the sum of
  its expansion in that basis.

  紧算符 Hermitian 谱定理（可分 Hilbert 空间情形）。

  设 `T` 是可分 Hilbert 空间 `E` 上的紧自伴算符。则 (1) `T` 的每个本征值都是
  实数；(2) 属于不同本征值的本征矢量正交；(3) 存在由 `T` 的本征矢量组成的
  `E` 的完备正交归一基；任意矢量都是它在该基下展开级数的和。 -/
theorem hermitian_spectral_theorem_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T)
    (hTsym : (T : E →ₗ[ℂ] E).IsSymmetric) :
    HasRealSpectrum (T : E →ₗ[ℂ] E) ∧ EigenvectorsOrthogonal (T : E →ₗ[ℂ] E) ∧
      HasHilbertEigenbasis (T : E →ₗ[ℂ] E) :=
  compact_spectral_theorem T hT hTsym

/-- **Degenerate eigenspaces have orthonormal bases** (finite-dimensional
case).  Every eigenspace of a self-adjoint operator on a finite-dimensional
complex inner-product space, degenerate or not, carries an orthonormal basis
of eigenvectors.

  简并本征子空间具有正交归一基（有限维情形）。有限维复内积空间上自伴算符的
  每个本征子空间（无论是否简并）都带有由本征矢量组成的正交归一基。 -/
theorem hermitian_eigenspace_orthonormalBasis_finiteDim
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (μ : ℂ) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ (Module.End.eigenspace T μ))) ℂ
        (Module.End.eigenspace T μ),
      ∀ i, IsEigenpair T μ ((b i : Module.End.eigenspace T μ) : E) :=
  eigenspace_hasOrthonormalBasis T μ

/-- **Non-zero eigenspaces of a compact self-adjoint operator** are
finite-dimensional and carry an orthonormal basis of eigenvectors.

  紧自伴算符的非零本征子空间是有限维的，并带有由本征矢量组成的正交归一基。 -/
theorem hermitian_eigenspace_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ ↥(Module.End.eigenspace (T : Module.End ℂ E) μ) ∧
      ∃ b : OrthonormalBasis
          (Fin (Module.finrank ℂ ↥(Module.End.eigenspace (T : Module.End ℂ E) μ))) ℂ
          ↥(Module.End.eigenspace (T : Module.End ℂ E) μ),
        ∀ i, IsEigenpair (T : E →ₗ[ℂ] E) μ
          ((b i : ↥(Module.End.eigenspace (T : Module.End ℂ E) μ)) : E) :=
  ⟨compact_eigenspace_finiteDimensional T hT hμ,
    compact_eigenspace_hasOrthonormalBasis T hT hμ⟩

/-! ## Concrete instance: the diagonal operator `diag(1, -1)` on `ℂ²` -/

/-- The self-adjoint diagonal operator `diag(1, -1)` on `ℂ²`.

  `ℂ²` 上的自伴对角算符 `diag(1, -1)`。 -/
noncomputable def diag2 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin !![(1 : ℂ), 0; 0, -1]

/-- The diagonal operator `diag(1, -1)` is self-adjoint.

  对角算符 `diag(1, -1)` 是自伴的。 -/
theorem diag2_isSymmetric : diag2.IsSymmetric := by
  rw [diag2]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

/-- The first standard basis vector is an eigenvector of `diag(1, -1)` with
eigenvalue `1`.

  第一个标准基矢量是 `diag(1, -1)` 的本征矢量，本征值为 `1`。 -/
theorem diag2_eigenpair_one :
    IsEigenpair diag2 (1 : ℂ) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  constructor
  · simp [EuclideanSpace.single]
  · ext i
    fin_cases i <;>
      simp [diag2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

/-- The second standard basis vector is an eigenvector of `diag(1, -1)` with
eigenvalue `-1`.

  第二个标准基矢量是 `diag(1, -1)` 的本征矢量，本征值为 `-1`。 -/
theorem diag2_eigenpair_negOne :
    IsEigenpair diag2 (-1 : ℂ) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  constructor
  · simp [EuclideanSpace.single]
  · ext i
    fin_cases i <;>
      simp [diag2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

/-- The eigenvectors of `diag(1, -1)` belonging to the distinct eigenvalues
`1` and `-1` are orthogonal.

  `diag(1, -1)` 属于不同本征值 `1` 与 `-1` 的本征矢量正交。 -/
theorem diag2_eigenvectors_orthogonal :
    inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- The two eigenvalues `1` and `-1` of `diag(1, -1)` are real.

  `diag(1, -1)` 的两个本征值 `1` 与 `-1` 都是实数。 -/
theorem diag2_eigenvalues_real :
    (∃ r : ℝ, (r : ℂ) = 1) ∧ (∃ r : ℝ, (r : ℂ) = -1) :=
  ⟨⟨1, by norm_num⟩, ⟨-1, by norm_num⟩⟩

/-- The finite-dimensional capstone applies to `diag(1, -1)`.

  有限维总定理适用于 `diag(1, -1)`。 -/
theorem diag2_spectral :
    HasRealSpectrum diag2 ∧ EigenvectorsOrthogonal diag2 ∧ HasOrthonormalEigenbasis diag2 :=
  hermitian_spectral_theorem_finiteDim diag2 diag2_isSymmetric

/-- The space `ℂ²` is exactly two-dimensional, so the eigenbasis produced by
the spectral theorem is a genuine two-element basis.

  `ℂ²` 恰为二维，故谱定理给出的本征基确实是含两个元素的基。 -/
theorem diag2_dim_two : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
  simp

/-- The eigenbasis index of the finite-dimensional capstone on `ℂ²` has
cardinality two.

  有限维总定理在 `ℂ²` 上的本征基指标集基数为 2。 -/
theorem diag2_eigenbasis_card :
    Fintype.card (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) = 2 := by
  simp

/-- The diagonal operator `diag(1, -1)` as a continuous linear operator.

  对角算符 `diag(1, -1)` 的连续线性算符形式。 -/
noncomputable def diag2CLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (diag2 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toContinuousLinearMap

/-- The diagonal operator `diag(1, -1)` is compact (its range is
finite-dimensional).

  对角算符 `diag(1, -1)` 是紧的（其值域有限维）。 -/
theorem diag2CLM_compact : IsCompactOperator diag2CLM := by
  rw [diag2CLM]
  exact isCompactOperator_of_locallyCompactSpace_rng _

/-- The compact capstone applies to `diag(1, -1)`: it has a complete
orthonormal Hilbert basis of eigenvectors.

  紧算符总定理适用于 `diag(1, -1)`：它具有由本征矢量组成的完备正交归一
  Hilbert 基。 -/
theorem diag2_compact_spectral :
    HasRealSpectrum diag2 ∧ EigenvectorsOrthogonal diag2 ∧ HasHilbertEigenbasis diag2 := by
  have h := hermitian_spectral_theorem_compact diag2CLM diag2CLM_compact
    (by simpa [diag2CLM] using diag2_isSymmetric)
  simpa [diag2CLM] using h

/-! ## Non-vacuity checks for the eigenspace statements -/

/-- On the one-dimensional space `ℂ`, the identity operator has the whole space
as its `1`-eigenspace, whose dimension is one; this is the degenerate
eigenspace of the identity.

  在一维空间 `ℂ` 上，恒等算符的 `1` 本征子空间是全空间，其维数为 1；这是
  恒等算符的简并本征子空间。 -/
theorem idC_eigenspace_finrank :
    Module.finrank ℂ (Module.End.eigenspace ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1) = 1 := by
  have h : Module.End.eigenspace ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1 = ⊤ := by
    ext x
    simp
  rw [h]
  simp

/-- The degenerate-eigenspace theorem, instantiated at the identity operator on
`ℂ`: the `1`-eigenspace is one-dimensional and carries an orthonormal basis of
eigenvectors.

  简并本征子空间定理在 `ℂ` 上恒等算符处的实例：`1` 本征子空间是一维的，并带有
  由本征矢量组成的正交归一基。 -/
theorem idC_eigenspace_check :
    Module.finrank ℂ (Module.End.eigenspace ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1) = 1 ∧
      ∃ b : OrthonormalBasis
          (Fin (Module.finrank ℂ (Module.End.eigenspace ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1)))
          ℂ (Module.End.eigenspace ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1),
        ∀ i, IsEigenpair ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1
          ((b i : Module.End.eigenspace ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1) : ℂ) :=
  ⟨idC_eigenspace_finrank,
    hermitian_eigenspace_orthonormalBasis_finiteDim
      ((1 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 1⟩

/-- The identity operator on `ℂ` as a continuous linear operator.

  `ℂ` 上恒等算符的连续线性算符形式。 -/
noncomputable def idCCLM : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ

/-- The identity operator on `ℂ` is compact (the space is
finite-dimensional).

  `ℂ` 上的恒等算符是紧的（空间有限维）。 -/
theorem idCCLM_compact : IsCompactOperator idCCLM := by
  rw [idCCLM]
  exact isCompactOperator_of_locallyCompactSpace_rng _

/-- The `1`-eigenspace of the identity operator on `ℂ` is one-dimensional.

  `ℂ` 上恒等算符的 `1` 本征子空间是一维的。 -/
theorem idCCLM_eigenspace_finrank :
    Module.finrank ℂ ↥(Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1) = 1 := by
  have h : Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1 = ⊤ := by
    ext x
    simp [idCCLM]
  rw [h]
  simp

/-- The compact non-zero-eigenspace theorem, instantiated at the identity
operator on `ℂ`: the `1`-eigenspace is one-dimensional, finite-dimensional and
carries an orthonormal basis of eigenvectors.

  紧算符非零本征子空间定理在 `ℂ` 上恒等算符处的实例：`1` 本征子空间是一维的、
  有限维的，并带有由本征矢量组成的正交归一基。 -/
theorem idCCLM_eigenspace_check :
    Module.finrank ℂ ↥(Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1) = 1 ∧
      FiniteDimensional ℂ ↥(Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1) ∧
      ∃ b : OrthonormalBasis
          (Fin (Module.finrank ℂ ↥(Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1))) ℂ
          ↥(Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1),
        ∀ i, IsEigenpair (idCCLM : ℂ →ₗ[ℂ] ℂ) 1
          ((b i : ↥(Module.End.eigenspace (idCCLM : Module.End ℂ ℂ) 1)) : ℂ) :=
  ⟨idCCLM_eigenspace_finrank,
    (hermitian_eigenspace_compact idCCLM idCCLM_compact (by norm_num : (1 : ℂ) ≠ 0)).1,
    (hermitian_eigenspace_compact idCCLM idCCLM_compact (by norm_num : (1 : ℂ) ≠ 0)).2⟩

/-! ## Necessity of self-adjointness -/

/-- Multiplication by the imaginary unit `I` on `ℂ` is not self-adjoint and
has the non-real eigenvalue `I`; hence the real-spectrum conclusion cannot be
dropped from the hypotheses.

  `ℂ` 上乘以虚数单位 `I` 的算符不是自伴的，且具有非实本征值 `I`；因此实谱
  结论不能从假设中删去。 -/
theorem not_hasRealSpectrum_smul_id_I :
    ¬ HasRealSpectrum ((Complex.I : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  intro h
  have hev : Module.End.HasEigenvalue ((Complex.I : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      Complex.I :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : ℂ)) ⟨by simp, one_ne_zero⟩
  obtain ⟨r, hr⟩ := h Complex.I hev
  have him := congrArg Complex.im hr
  simp at him

end Hermitian
