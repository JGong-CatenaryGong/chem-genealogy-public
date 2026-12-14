/-
  ChemLean.CASSCF — CASSCF Active-Space Unitary Invariance
  Definitions layer.

  【中文】本模块定义 CASSCF 活性空间酉不变性形式化所需的数学对象：
  * 活性轨道空间 `ActiveOrbital m` 与组态空间 `CIState d`（有限维复 Hilbert 空间）；
  * 由 `m × m` 酉矩阵在 `d` 维组态空间上诱导的酉作用 `ciAction`；
  * 协变 Hamilton 量 `covariantHamiltonian`（`e H e†`）与 Rayleigh 商能量 `rayleighEnergy`；
  * 活性单粒子约化密度矩阵在轨道基下的变换 `oneRDMConj` 及其占据数谱 `occupationSpectrum`；
  * 完整 CI 模型 `FullCIModel`：活性轨道酉群到组态空间酉群的幺半群同态；
  * 具体见证：二轨道交换矩阵 `swapUnitary` 与单组态截断子空间 `singleConfigSubspace`。

  [English] This module defines the mathematical objects needed for the formalization of
  CASSCF active-space unitary invariance:
  * the active-orbital space `ActiveOrbital m` and the configuration space `CIState d`
    (finite-dimensional complex Hilbert spaces);
  * the unitary action `ciAction` on the `d`-dimensional configuration space induced by an
    `m × m` unitary matrix;
  * the covariant Hamiltonian `covariantHamiltonian` (`e H e†`) and the Rayleigh-quotient
    energy `rayleighEnergy`;
  * the active one-particle reduced density matrix transformed in the orbital basis,
    `oneRDMConj`, and its occupation-number spectrum `occupationSpectrum`;
  * the full-CI model `FullCIModel`: a monoid homomorphism from the active-orbital unitary
    group to the unitary group of the configuration space;
  * concrete witnesses: the two-orbital swap matrix `swapUnitary` and the single-configuration
    truncated subspace `singleConfigSubspace`.
-/
import ChemLean.Kernel.Symmetry
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】活性轨道空间：`m` 个活性正交归一轨道张成的复 Hilbert 空间。
[English] Active-orbital space: the complex Hilbert space spanned by `m` orthonormal active
orbitals. -/
abbrev ActiveOrbital (m : ℕ) := EuclideanSpace ℂ (Fin m)

/-- 【中文】组态空间：`d` 个组态（行列式或自旋匹配组态态函数）张成的复 Hilbert 空间。
[English] Configuration space: the complex Hilbert space spanned by `d` configurations
(determinants or spin-adapted configuration state functions). -/
abbrev CIState (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- 【中文】`m` 个活性轨道上的酉群。
[English] The unitary group on `m` active orbitals. -/
abbrev ActiveUnitary (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ

/-- 【中文】组态空间上的连续线性算子（Hamilton 量或一般可观测量）。
[English] Continuous linear operators on the configuration space (Hamiltonians or general
observables). -/
abbrev CIOperator (d : ℕ) := CIState d →L[ℂ] CIState d

/-- 【中文】把 `m × m` 酉矩阵实现为组态空间上的酉算子。矩阵 `U` 经
`Matrix.toEuclideanCLM` 视为 `EuclideanSpace` 上的连续线性算子；`U` 的酉性保证它属于
连续线性算子 C\*-代数中的 `unitary` 子幺半群。
[English] Realize an `m × m` unitary matrix as a unitary operator on the configuration space.
The matrix `U` is viewed, via `Matrix.toEuclideanCLM`, as a continuous linear operator on
`EuclideanSpace`; unitarity of `U` places it in the `unitary` submonoid of the C\*-algebra of
continuous linear operators. -/
def ciUnitary (d : ℕ) (U : ActiveUnitary d) : unitary (CIState d →L[ℂ] CIState d) :=
  ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (U : Matrix (Fin d) (Fin d) ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · rw [← map_star, ← map_mul, Unitary.coe_star_mul_self U, map_one]
    · rw [← map_star, ← map_mul]
      have h : ((U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
        simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
      rw [h, map_one]⟩

/-- 【中文】酉矩阵在组态空间上的等距线性等价作用。
[English] The isometric linear equivalence action of a unitary matrix on the configuration
space. -/
def ciAction (d : ℕ) (U : ActiveUnitary d) : CIState d ≃ₗᵢ[ℂ] CIState d :=
  Unitary.linearIsometryEquiv (ciUnitary d U)

/-- 【中文】`ciAction` 的作用公式：先经 `Matrix.toEuclideanCLM` 作用，再取 `EuclideanSpace`
的 `WithLp` 表示。
[English] Action formula for `ciAction`: act through `Matrix.toEuclideanCLM`, expressed in the
`WithLp` representation of `EuclideanSpace`. -/
@[simp] theorem ciAction_apply (d : ℕ) (U : ActiveUnitary d) (Ψ : CIState d) :
    ciAction d U Ψ =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (U : Matrix (Fin d) (Fin d) ℂ) Ψ :=
  rfl

/-- 【中文】`ciAction` 是幺半群同态：`ciAction (U * V) = ciAction U * ciAction V`。
[English] `ciAction` is a monoid homomorphism: `ciAction (U * V) = ciAction U * ciAction V`. -/
theorem ciAction_mul (d : ℕ) (U V : ActiveUnitary d) :
    ciAction d (U * V) = ciAction d U * ciAction d V := by
  ext Ψ
  simp [ciAction_apply, Matrix.mulVec_mulVec]

/-- 【中文】`ciAction` 把单位矩阵送到恒等作用。
[English] `ciAction` sends the identity matrix to the identity action. -/
theorem ciAction_one (d : ℕ) : ciAction d 1 = 1 := by
  ext Ψ
  simp [ciAction_apply]

instance (d : ℕ) : SMul (ActiveUnitary d) (CIState d) where
  smul U Ψ := ciAction d U Ψ

instance (d : ℕ) : MulAction (ActiveUnitary d) (CIState d) where
  one_smul Ψ := by
    change ciAction d 1 Ψ = Ψ
    rw [ciAction_one]
    rfl
  mul_smul U V Ψ := by
    change ciAction d (U * V) Ψ = ciAction d U (ciAction d V Ψ)
    rw [ciAction_mul]
    rfl

/-- 【中文】协变 Hamilton 量：在组态空间等距等价 `e` 下作 `H ↦ e H e⁻¹`。
卡片中"全部 Hamilton 矩阵元均作协变变换"在此实现为该共轭作用。
[English] Covariant Hamiltonian: under an isometric equivalence `e` of the configuration space,
`H ↦ e H e⁻¹`. The card's requirement that all Hamiltonian matrix elements transform
covariantly is implemented as this conjugation action. -/
def covariantHamiltonian {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d) (H : CIOperator d) :
    CIOperator d :=
  e.conjStarAlgEquiv H

/-- 【中文】组态空间中的期望值 `⟪Ψ, H Ψ⟫`（复 Hilbert 内积对第一个变量共轭线性）。
[English] Expectation value `⟪Ψ, H Ψ⟫` in the configuration space (the complex Hilbert inner
product is conjugate-linear in its first argument). -/
def expectation {d : ℕ} (H : CIOperator d) (Ψ : CIState d) : ℂ :=
  inner ℂ Ψ (H Ψ)

/-- 【中文】变分 CASSCF 能量：Rayleigh 商
`E = Re⟪Ψ, H Ψ⟫ / Re⟪Ψ, Ψ⟫`。分母为零时该表达式在 Lean 中取值为 `0`，这是总函数化处理的
约定；物理上只使用归一化态 `⟪Ψ, Ψ⟫ = 1`。
[English] Variational CASSCF energy: the Rayleigh quotient
`E = Re⟪Ψ, H Ψ⟫ / Re⟪Ψ, Ψ⟫`. When the denominator vanishes, Lean's total-division convention
sets the expression to `0`; physically only normalized states `⟪Ψ, Ψ⟫ = 1` are used. -/
def rayleighEnergy {d : ℕ} (H : CIOperator d) (Ψ : CIState d) : ℝ :=
  (expectation H Ψ).re / (inner ℂ Ψ Ψ).re

/-- 【中文】活性单粒子约化密度矩阵在轨道基下的变换：`Γ ↦ U Γ U†`。
[English] Transformation of the active one-particle reduced density matrix in the orbital
basis: `Γ ↦ U Γ U†`. -/
def oneRDMConj {m : ℕ} (U : ActiveUnitary m) (Γ : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  (U : Matrix (Fin m) (Fin m) ℂ) * Γ * star (U : Matrix (Fin m) (Fin m) ℂ)

/-- 【中文】占据数谱：活性单粒子约化密度矩阵的特征多项式根集。对 Hermite 矩阵 `Γ`，这些根
就是占据数（实数）；未在定义中强制 Hermite 性，因为特征多项式对一般矩阵也有定义。
[English] Occupation-number spectrum: the set of roots of the characteristic polynomial of the
active one-particle reduced density matrix. For a Hermitian `Γ` these roots are the (real)
occupation numbers; Hermiticity is not forced in the definition because the characteristic
polynomial is defined for general matrices. -/
def occupationSpectrum {m : ℕ} (Γ : Matrix (Fin m) (Fin m) ℂ) : Set ℂ :=
  {z | Γ.charpoly.IsRoot z}

/-- 【中文】完整 CI 模型。`rep` 是活性轨道酉群到组态空间酉群的幺半群同态；它表示"完整组态
空间包含所选活性电子的全部组态，因而任意活性轨道酉旋转都诱导组态空间上的一个酉变换"这一
模型假设。`rep` 的幺半群同态性质保证旋转的复合与单位元正确作用。
[English] Full-CI model. `rep` is a monoid homomorphism from the active-orbital unitary group to
the unitary group of the configuration space. It encodes the model assumption that the full
configuration space contains every configuration of the chosen active electrons, so that every
active-orbital unitary rotation induces a unitary transformation of the configuration space. The
monoid-homomorphism property ensures that compositions and the identity act correctly. -/
structure FullCIModel (m d : ℕ) where
  rep : ActiveUnitary m →* ActiveUnitary d

namespace FullCIModel

variable {m d : ℕ} (M : FullCIModel m d)

/-- 【中文】模型在组态空间上的酉作用。
[English] The unitary action of the model on the configuration space. -/
def act (U : ActiveUnitary m) : CIState d ≃ₗᵢ[ℂ] CIState d :=
  ciAction d (M.rep U)

/-- 【中文】模型下的协变 Hamilton 量：`H ↦ act U · H · (act U)⁻¹`。
[English] The covariant Hamiltonian in the model: `H ↦ act U · H · (act U)⁻¹`. -/
def covariant (U : ActiveUnitary m) (H : CIOperator d) : CIOperator d :=
  (M.act U).conjStarAlgEquiv H

/-- 【中文】`act` 的定义展开。
[English] Definitional unfolding of `act`. -/
@[simp] theorem act_def (U : ActiveUnitary m) :
    M.act U = ciAction d (M.rep U) := rfl

/-- 【中文】`covariant` 的定义展开。
[English] Definitional unfolding of `covariant`. -/
@[simp] theorem covariant_def (U : ActiveUnitary m) (H : CIOperator d) :
    M.covariant U H = (M.act U).conjStarAlgEquiv H := rfl

/-- 【中文】完整 CI 模型的非空实例：组态空间维数等于活性轨道数，表示同态取恒等。它对应
一个每个活性轨道贡献一个组态的自由粒子型完整 CI 扇区，用于排除空模型。
[English] A nonempty instance of a full-CI model: the configuration-space dimension equals the
number of active orbitals and the representation is the identity. This corresponds to a
free-particle-like full-CI sector with one configuration per active orbital, and rules out an
empty model. -/
def idModel (m : ℕ) : FullCIModel m m where
  rep := MonoidHom.id (ActiveUnitary m)

end FullCIModel

/-- 【中文】二轨道交换矩阵 `[[0,1],[1,0]]`，一个非平凡的复酉矩阵（实正交，det = -1）。
[English] The two-orbital swap matrix `[[0,1],[1,0]]`, a nontrivial complex unitary matrix
(real orthogonal, determinant `-1`). -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- 【中文】交换矩阵作为酉群的元素。
[English] The swap matrix as an element of the unitary group. -/
def swapUnitary : ActiveUnitary 2 :=
  ⟨swapMatrix, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- 【中文】只含一个组态（第一个基向量）的截断 CI 子空间，用于对照"完整组态空间"假设。
[English] The truncated CI subspace spanned by a single configuration (the first basis vector),
used to contrast with the "full configuration space" hypothesis. -/
def singleConfigSubspace : Submodule ℂ (CIState 2) :=
  Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)}

end

end ChemLean.CASSCF
