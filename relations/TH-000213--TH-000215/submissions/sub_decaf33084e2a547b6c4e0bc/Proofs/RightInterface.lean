/-
  Proofs/RightInterface.lean — interface copy of theory TH-000215
  theory_no: TH-000215
  version: 1
  submission_id: sub_8240ce83160d980e1f23f3c3
  Entry namespace: ChemLean.CASSCF
  Content copied verbatim from the accepted formalization (Definitions, Proofs,
  Statements, Theory); declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Symmetry
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/- ===== source: right/Definitions.lean ===== -/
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

/- ===== source: right/Proofs/UnitaryAction.lean ===== -/
/-
  ChemLean.CASSCF — unitary action and energy invariance
  Proof layer: isometry and covariance.

  【中文】本文件证明：组态空间上的酉作用保持内积；协变 Hamilton 量下的期望值与 Rayleigh
  商能量在酉作用下不变。这些是主定理 `casscf_activeUnitary_invariance` 的分析核心。
  [English] This file proves that the unitary action on the configuration space preserves the
  inner product, and that expectation values and the Rayleigh-quotient energy are invariant
  under the unitary action with a covariant Hamiltonian. These are the analytic core of the
  primary theorem `casscf_activeUnitary_invariance`.
-/

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】酉作用是等距的：`⟪U Ψ, U Φ⟫ = ⟪Ψ, Φ⟫`。
[English] The unitary action is isometric: `⟪U Ψ, U Φ⟫ = ⟪Ψ, Φ⟫`. -/
theorem ciAction_inner (d : ℕ) (U : ActiveUnitary d) (Ψ Φ : CIState d) :
    inner ℂ (ciAction d U Ψ) (ciAction d U Φ) = inner ℂ Ψ Φ :=
  (ciAction d U).inner_map_map Ψ Φ

/-- 【中文】酉作用保持范数平方（等价地保持内积对角元）。
[English] The unitary action preserves the squared norm (equivalently, the diagonal of the
inner product). -/
theorem ciAction_inner_self (d : ℕ) (U : ActiveUnitary d) (Ψ : CIState d) :
    inner ℂ (ciAction d U Ψ) (ciAction d U Ψ) = inner ℂ Ψ Ψ :=
  ciAction_inner d U Ψ Ψ

/-- 【中文】酉作用是双射，因此完整组态空间在该作用下稳定。
[English] The unitary action is bijective, so the full configuration space is stable under it. -/
theorem ciAction_bijective (d : ℕ) (U : ActiveUnitary d) :
    Function.Bijective (ciAction d U) :=
  (ciAction d U).bijective

/-- 【中文】把活性轨道酉群在完整组态空间上的作用登记为 kernel 的对称性作用接口
`ChemLean.Kernel.SymmetryAction`。该接口只记录群与作用空间，不引入额外物理假设。
[English] Register the active-orbital unitary group action on the full configuration space as the
kernel symmetry-action interface `ChemLean.Kernel.SymmetryAction`. The interface records only the
group and the acted-on space and introduces no additional physical assumption. -/
def ciSymmetryAction (d : ℕ) :
    ChemLean.Kernel.SymmetryAction (ActiveUnitary d) (CIState d) where
  label := "active-orbital unitary group on the full CI space"

/-- 【中文】波函数范数平方是 kernel 意义下 `IsInvariantObservable` 的观测量：对任意活性酉
变换 `U` 与任意态 `Ψ`，`‖U Ψ‖² = ‖Ψ‖²`。这直接复用 kernel 的对称性不变量接口。
[English] The squared wavefunction norm is an `IsInvariantObservable` in the kernel sense: for
every active unitary `U` and every state `Ψ`, `‖U Ψ‖² = ‖Ψ‖²`. This directly reuses the kernel's
symmetry-invariant interface. -/
theorem norm_isInvariantObservable (d : ℕ) :
    ChemLean.Kernel.IsInvariantObservable (G := ActiveUnitary d) (X := CIState d)
      (fun Ψ => (inner ℂ Ψ Ψ).re) := by
  intro U Ψ
  change (inner ℂ (ciAction d U Ψ) (ciAction d U Ψ)).re = (inner ℂ Ψ Ψ).re
  rw [ciAction_inner_self]

/-- 【中文】协变 Hamilton 量下的期望值不变：
`⟪e Ψ, (e H e⁻¹)(e Ψ)⟫ = ⟪Ψ, H Ψ⟫`。
[English] Expectation values are invariant under a covariant Hamiltonian:
`⟪e Ψ, (e H e⁻¹)(e Ψ)⟫ = ⟪Ψ, H Ψ⟫`. -/
theorem expectation_covariant {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d)
    (H : CIOperator d) (Ψ : CIState d) :
    expectation (covariantHamiltonian e H) (e Ψ) = expectation H Ψ := by
  show inner ℂ (e Ψ) (e.conjStarAlgEquiv H (e Ψ)) = inner ℂ Ψ (H Ψ)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [show e.symm (e Ψ) = Ψ from e.symm_apply_apply Ψ]
  rw [LinearIsometryEquiv.inner_map_map]

/-- 【中文】Rayleigh 商能量在协变 Hamilton 量下不变。
[English] The Rayleigh-quotient energy is invariant under a covariant Hamiltonian. -/
theorem rayleighEnergy_conj {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d)
    (H : CIOperator d) (Ψ : CIState d) :
    rayleighEnergy (covariantHamiltonian e H) (e Ψ) = rayleighEnergy H Ψ := by
  unfold rayleighEnergy
  rw [expectation_covariant]
  rw [LinearIsometryEquiv.inner_map_map]

/-- 【中文】在完整 CI 模型 `M` 下，任意活性轨道酉变换 `U` 与协变 Hamilton 量
`M.covariant U H` 使 CASSCF 能量不变：
`E(M.act U Ψ, M.covariant U H) = E(Ψ, H)`。
[English] Under a full-CI model `M`, every active-orbital unitary `U` together with the
covariant Hamiltonian `M.covariant U H` leaves the CASSCF energy invariant:
`E(M.act U Ψ, M.covariant U H) = E(Ψ, H)`. -/
theorem energy_invariant_of_model {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (H : CIOperator d) (Ψ : CIState d) :
    rayleighEnergy (M.covariant U H) (M.act U Ψ) = rayleighEnergy H Ψ :=
  rayleighEnergy_conj (M.act U) H Ψ

/-- 【中文】更强形式：不仅能量，任意协变可观测量的期望值在完整 CI 模型的活性酉作用下不变。
这是"波函数作为 Hilbert 空间中的态不变"的可操作表述：所有协变矩阵元一致。
[English] Stronger form: not only the energy, but the expectation value of every covariant
observable is invariant under the active unitary action of a full-CI model. This is the
operational formulation of "the wavefunction is unchanged as an element of Hilbert space": all
covariant matrix elements agree. -/
theorem observable_equivariance {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (A : CIOperator d) (Ψ : CIState d) :
    expectation (M.covariant U A) (M.act U Ψ) = expectation A Ψ :=
  expectation_covariant (M.act U) A Ψ

/-- 【中文】协变变换保持自伴性：若 `H` 自伴，则 `e H e⁻¹` 自伴。因此协变 Hamilton 量仍是
物理上合法的 Hamilton 量。
[English] Covariant transformation preserves self-adjointness: if `H` is self-adjoint then so is
`e H e⁻¹`. Hence the covariant Hamiltonian remains a physically admissible Hamiltonian. -/
theorem covariant_isSelfAdjoint {d : ℕ} (e : CIState d ≃ₗᵢ[ℂ] CIState d)
    {H : CIOperator d} (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (covariantHamiltonian e H) := by
  rw [covariantHamiltonian]
  change star (e.conjStarAlgEquiv H) = e.conjStarAlgEquiv H
  rw [show star (e.conjStarAlgEquiv H) = e.conjStarAlgEquiv (star H) from
    (map_star e.conjStarAlgEquiv H).symm]
  rw [show star H = H from hH]

end

end ChemLean.CASSCF

/- ===== source: right/Proofs/OneRDM.lean ===== -/
/-
  ChemLean.CASSCF — active one-particle reduced density matrix
  Proof layer: natural-orbital occupation numbers versus orbital-basis readouts.

  【中文】本文件证明：活性轨道酉变换 `Γ ↦ U Γ U†` 保持活性单粒子约化密度矩阵的特征多项式、
  迹与占据数谱；但轨道基下的对角元（一个"逐轨道读出"的候选）并不保持不变。后者用二轨道
  交换矩阵与 `diag(2,0)` 的具体反例给出。
  [English] This file proves that the active-orbital unitary transformation `Γ ↦ U Γ U†`
  preserves the characteristic polynomial, trace, and occupation-number spectrum of the active
  one-particle reduced density matrix; however, the diagonal entries in a chosen orbital basis
  (a candidate per-orbital readout) are not invariant. The latter is witnessed concretely by the
  two-orbital swap matrix acting on `diag(2,0)`.
-/

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】活性 1-RDM 的特征多项式在活性轨道酉变换下不变：
`charpoly (U Γ U†) = charpoly Γ`。证明用 `charpoly (AB) = charpoly (BA)` 与 `U† U = 1`。
[English] The characteristic polynomial of the active 1-RDM is invariant under active-orbital
unitary transformations: `charpoly (U Γ U†) = charpoly Γ`. The proof uses
`charpoly (AB) = charpoly (BA)` and `U† U = 1`. -/
theorem oneRDM_charpoly_invariant {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    (oneRDMConj U Γ).charpoly = Γ.charpoly := by
  unfold oneRDMConj
  calc (((U : Matrix (Fin m) (Fin m) ℂ) * Γ * star (U : Matrix (Fin m) (Fin m) ℂ)).charpoly)
      = ((((U : Matrix (Fin m) (Fin m) ℂ) * Γ) * star (U : Matrix (Fin m) (Fin m) ℂ)).charpoly) := rfl
    _ = ((star (U : Matrix (Fin m) (Fin m) ℂ) *
          ((U : Matrix (Fin m) (Fin m) ℂ) * Γ)).charpoly) :=
        Matrix.charpoly_mul_comm _ _
    _ = (((star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) *
          Γ).charpoly) := by
        rw [Matrix.mul_assoc]
    _ = Γ.charpoly := by
        have h : (star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
          simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
        rw [h, Matrix.one_mul]

/-- 【中文】活性 1-RDM 的迹在活性轨道酉变换下不变。对物理的 1-RDM，迹等于活性电子数 `n`。
[English] The trace of the active 1-RDM is invariant under active-orbital unitary
transformations. For a physical 1-RDM the trace equals the number `n` of active electrons. -/
theorem oneRDM_trace_invariant {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (oneRDMConj U Γ) = Matrix.trace Γ := by
  unfold oneRDMConj
  rw [Matrix.trace_mul_cycle]
  have h : (star (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
  rw [h, Matrix.one_mul]

/-- 【中文】占据数谱在活性轨道酉变换下不变。这是"活性自然轨道本征值是占据数"这一断言的
谱论内容：谱本身是酉不变量，而逐轨道对角读出不是。
[English] The occupation-number spectrum is invariant under active-orbital unitary
transformations. This is the spectral content of the statement that "active natural-orbital
eigenvalues are occupation numbers": the spectrum itself is a unitary invariant, whereas
per-orbital diagonal readouts are not. -/
theorem occupationSpectrum_invariant {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    occupationSpectrum (oneRDMConj U Γ) = occupationSpectrum Γ := by
  ext z
  simp [occupationSpectrum, oneRDM_charpoly_invariant U Γ]

/-- 【中文】具体的活性 1-RDM 例子：`diag(2,0)`，即第一个活性轨道占据数为 2、第二个为 0。
[English] A concrete active 1-RDM example: `diag(2,0)`, i.e. occupation number 2 in the first
active orbital and 0 in the second. -/
def exampleRDM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, 0; 0, 0]

/-- 【中文】在交换基下，`diag(2,0)` 变换为 `diag(0,2)`，因此 `(0,0)` 对角元从 `2` 变为 `0`。
这给出"逐轨道读出依赖轨道基"的显式见证，对应卡片"活性轨道能量不是唯一可观测量"的
表示依赖性一面。
[English] In the swapped basis, `diag(2,0)` becomes `diag(0,2)`, so the `(0,0)` diagonal entry
changes from `2` to `0`. This gives an explicit witness that a per-orbital readout depends on the
orbital basis, corresponding to the representation-dependence side of the card's statement that
active orbital energies are not unique observables. -/
theorem diagonalReadout_not_invariant :
    (oneRDMConj swapUnitary exampleRDM) (0 : Fin 2) (0 : Fin 2) ≠
      exampleRDM (0 : Fin 2) (0 : Fin 2) := by
  norm_num [oneRDMConj, swapUnitary, swapMatrix, exampleRDM, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- 【中文】同一反例中，`(1,1)` 对角元从 `0` 变为 `2`。
[English] In the same counterexample, the `(1,1)` diagonal entry changes from `0` to `2`. -/
theorem diagonalReadout_swapped :
    (oneRDMConj swapUnitary exampleRDM) (1 : Fin 2) (1 : Fin 2) = 2 := by
  norm_num [oneRDMConj, swapUnitary, swapMatrix, exampleRDM, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- 【中文】尽管逐轨道读出改变，该例子的占据数谱仍不变；与 `diagonalReadout_not_invariant`
合起来说明"谱不变量"与"基依赖读出"的区别。
[English] Although the per-orbital readout changes, the occupation-number spectrum of this
example is unchanged; together with `diagonalReadout_not_invariant` this distinguishes the
spectral invariant from the basis-dependent readout. -/
theorem exampleRDM_spectrum_invariant :
    occupationSpectrum (oneRDMConj swapUnitary exampleRDM) = occupationSpectrum exampleRDM :=
  occupationSpectrum_invariant swapUnitary exampleRDM

end

end ChemLean.CASSCF

/- ===== source: right/Proofs/Truncation.lean ===== -/
/-
  ChemLean.CASSCF — full configuration space versus truncated CI
  Proof layer: the completeness hypothesis is not removable.

  【中文】本文件给出截断 CI 的反例：只含一个组态的一维子空间在活性轨道交换下不被保持，
  旋转后的态离开该子空间。因此"完整组态空间"假设不能替换为任意截断 CI 展开；这与卡片
  明确声明的适用范围一致。
  [English] This file gives a truncated-CI counterexample: the one-dimensional subspace spanned
  by a single configuration is not preserved by an active-orbital swap, and the rotated state
  leaves that subspace. Hence the "full configuration space" hypothesis cannot be replaced by an
  arbitrary truncated CI expansion, in agreement with the card's explicit scope restriction.
-/

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】交换酉作用把第一个基组态送到第二个基组态。
[English] The swap unitary action sends the first basis configuration to the second. -/
theorem swap_action_single :
    ciAction 2 swapUnitary (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [ciAction_apply]
  ext i
  fin_cases i <;>
    simp [swapUnitary, swapMatrix, Matrix.mulVec, dotProduct]

/-- 【中文】第二个基组态不属于只含第一个基组态的截断子空间。
[English] The second basis configuration does not belong to the truncated subspace spanned by
the first basis configuration. -/
theorem single_one_not_mem_singleConfigSubspace :
    EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∉ singleConfigSubspace := by
  intro h
  rw [singleConfigSubspace, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have h1 := congrArg (fun x : CIState 2 => x.ofLp 1) hc
  simp at h1

/-- 【中文】截断子空间是真正的子空间，不等于完整组态空间。
[English] The truncated subspace is a proper subspace, not the full configuration space. -/
theorem singleConfigSubspace_ne_top : singleConfigSubspace ≠ ⊤ := by
  intro h
  have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ singleConfigSubspace := by
    rw [h]
    exact Submodule.mem_top
  exact single_one_not_mem_singleConfigSubspace hmem

/-- 【中文】截断 CI 不被活性酉作用保持：存在一个活性酉变换与一个属于该截断子空间的态，
其旋转后离开该子空间。这直接说明完整组态空间假设不可省略。
[English] Truncated CI is not preserved by active unitary actions: there exist an active unitary
and a state in the truncated subspace whose rotated image leaves the subspace. This directly
shows that the full-configuration-space hypothesis cannot be omitted. -/
theorem truncatedCI_not_invariant :
    ∃ (U : ActiveUnitary 2) (Ψ : CIState 2),
      Ψ ∈ singleConfigSubspace ∧ ciAction 2 U Ψ ∉ singleConfigSubspace := by
  refine ⟨swapUnitary, EuclideanSpace.single (0 : Fin 2) (1 : ℂ), ?_, ?_⟩
  · exact Submodule.subset_span (Set.mem_singleton _)
  · rw [swap_action_single]
    exact single_one_not_mem_singleConfigSubspace

end

end ChemLean.CASSCF

/- ===== source: right/Proofs/Checks.lean ===== -/
/-
  ChemLean.CASSCF — non-vacuity and concrete checks
  Proof layer: witness models and states.

  【中文】本文件提供非空性/非平凡性见证：完整 CI 模型 `idModel` 是非空实例；二轨道交换酉
  作用把第一基组态送到第二基组态，因此作用不是恒等；恒等 Hamilton 量下的能量为 1，且主定理
  在态发生改变时仍给出相等的能量。
  [English] This file provides non-vacuity/nontriviality witnesses: the full-CI model `idModel`
  is a nonempty instance; the two-orbital swap unitary sends the first basis configuration to the
  second, so the action is not the identity; the energy for the identity Hamiltonian is 1, and the
  primary theorem still gives equal energies while the state changes.
-/

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】二轨道完整 CI 模型的具体实例（表示同态取恒等）。
[English] A concrete two-orbital full-CI model instance (the representation is the identity). -/
def exampleModel : FullCIModel 2 2 :=
  FullCIModel.idModel 2

/-- 【中文】第一基组态 `e₀`。
[English] The first basis configuration `e₀`. -/
def examplePsi : CIState 2 :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- 【中文】交换作用不是恒等：`e₀` 被送到 `e₁ ≠ e₀`。
[English] The swap action is not the identity: `e₀` is sent to `e₁ ≠ e₀`. -/
theorem swap_action_nontrivial :
    ciAction 2 swapUnitary examplePsi ≠ examplePsi := by
  rw [examplePsi, swap_action_single]
  intro h
  have h1 := congrArg (fun x : CIState 2 => x.ofLp 0) h
  simp at h1

/-- 【中文】模型实例非空且作用非平凡。
[English] The model instance is nonempty and the action is nontrivial. -/
theorem exampleModel_nontrivial :
    (exampleModel.act swapUnitary) ≠ (LinearIsometryEquiv.refl ℂ (CIState 2)) := by
  intro h
  have h1 : exampleModel.act swapUnitary examplePsi = examplePsi := by
    rw [h]
    rfl
  exact swap_action_nontrivial h1

/-- 【中文】恒等 Hamilton 量是自伴的，因此主定理的自伴性假设可满足。
[English] The identity Hamiltonian is self-adjoint, so the self-adjointness hypothesis of the
primary theorem is satisfiable. -/
theorem identity_isSelfAdjoint :
    IsSelfAdjoint (ContinuousLinearMap.id ℂ (CIState 2)) := by
  change star (ContinuousLinearMap.id ℂ (CIState 2)) = ContinuousLinearMap.id ℂ (CIState 2)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]

/-- 【中文】恒等 Hamilton 量下，第一基组态的能量为 `1`。
[English] Under the identity Hamiltonian, the energy of the first basis configuration is `1`. -/
theorem example_energy_value :
    rayleighEnergy (ContinuousLinearMap.id ℂ (CIState 2)) examplePsi = 1 := by
  simp [rayleighEnergy, expectation, examplePsi]

/-- 【中文】主定理在具体实例中的结论：交换作用改变了态，但恒等（协变）Hamilton 量下的能量
仍相等。由于 `swap_action_nontrivial` 已证明态确实改变，这个等式不是定义展开的 `rfl`。
[English] The primary theorem's conclusion in a concrete instance: the swap action changes the
state, yet the energy under the identity (covariant) Hamiltonian remains equal. Since
`swap_action_nontrivial` proves the state really changes, this equality is not a definitional
`rfl`. -/
theorem example_energy_invariance :
    rayleighEnergy (exampleModel.covariant swapUnitary
        (ContinuousLinearMap.id ℂ (CIState 2)))
        (exampleModel.act swapUnitary examplePsi) =
      rayleighEnergy (ContinuousLinearMap.id ℂ (CIState 2)) examplePsi :=
  energy_invariant_of_model exampleModel swapUnitary _ examplePsi

/-- 【中文】协变恒等 Hamilton 量仍是恒等，因此上述例子的能量可直接算为 `1`。
[English] The covariant identity Hamiltonian is still the identity, so the energy in the above
example can be computed directly as `1`. -/
theorem example_energy_invariance_value :
    rayleighEnergy (exampleModel.covariant swapUnitary
        (ContinuousLinearMap.id ℂ (CIState 2)))
        (exampleModel.act swapUnitary examplePsi) = 1 := by
  rw [example_energy_invariance]
  exact example_energy_value

end

end ChemLean.CASSCF

/- ===== source: right/Statements.lean ===== -/
/-
  ChemLean.CASSCF — CASSCF Active-Space Unitary Invariance
  Statement layer: the primary theorem and its main corollaries.

  【中文】本模块把理论卡 TH-000215 的陈述组装成主定理
  `casscf_activeUnitary_invariance`。设 `M` 是一个完整 CI 模型（活性轨道酉群到组态空间
  酉群的幺半群同态），`U` 是任意活性轨道酉变换，`H` 是组态空间上的（连续线性）Hamilton
  量，`Ψ` 是组态空间中的波函数。令 `M.act U` 为诱导的组态空间酉作用，`M.covariant U H`
  为协变 Hamilton 量 `M.act U · H · (M.act U)⁻¹`。主定理断言：
  1. 变分 CASSCF 能量不变：`E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`；
  2. 更强的逐可观测量形式：对任意可观测量 `A`，
     `⟪M.act U Ψ, (M.covariant U A)(M.act U Ψ)⟫ = ⟪Ψ, A Ψ⟫`；
  3. 态的范数不变：`⟪M.act U Ψ, M.act U Ψ⟫ = ⟪Ψ, Ψ⟫`；
  4. `M.act U` 是组态空间上的双射，因此完整组态空间在该作用下稳定；
  5. 协变 Hamilton 量 `M.covariant U H` 仍自伴。

  另外给出：
  * `casscf_energy_invariance`：主定理的能量分量；
  * `naturalOccupation_spectrum_invariance`：活性 1-RDM 的占据数谱在 `Γ ↦ U Γ U†` 下不变；
  * `activeOrbitalEnergy_readout_not_unique`：逐轨道对角读出不是酉不变量（具体反例）；
  * `truncatedCI_breaks_invariance`：单组态截断 CI 不被活性酉作用保持，故完整组态空间
    假设不可省；
  * `fullCI_action_bijective_isometry`：完整组态空间上的酉作用是双射等距。

  [English] This module assembles the statement of theory card TH-000215 into the primary
  theorem `casscf_activeUnitary_invariance`. Let `M` be a full-CI model (a monoid homomorphism
  from the active-orbital unitary group to the unitary group of the configuration space), `U` an
  arbitrary active-orbital unitary, `H` a (continuous linear) Hamiltonian on the configuration
  space, and `Ψ` a wavefunction in the configuration space. Let `M.act U` be the induced unitary
  action on the configuration space and `M.covariant U H` the covariant Hamiltonian
  `M.act U · H · (M.act U)⁻¹`. The primary theorem asserts:
  1. the variational CASSCF energy is invariant: `E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`;
  2. the stronger per-observable form: for every observable `A`,
     `⟪M.act U Ψ, (M.covariant U A)(M.act U Ψ)⟫ = ⟪Ψ, A Ψ⟫`;
  3. the state norm is invariant: `⟪M.act U Ψ, M.act U Ψ⟫ = ⟪Ψ, Ψ⟫`;
  4. `M.act U` is a bijection of the configuration space, so the full configuration space is
     stable under the action;
  5. the covariant Hamiltonian `M.covariant U H` remains self-adjoint.

  The module also provides:
  * `casscf_energy_invariance`: the energy component of the primary theorem;
  * `naturalOccupation_spectrum_invariance`: the occupation-number spectrum of the active 1-RDM
    is invariant under `Γ ↦ U Γ U†`;
  * `activeOrbitalEnergy_readout_not_unique`: the per-orbital diagonal readout is not a unitary
    invariant (a concrete counterexample);
  * `truncatedCI_breaks_invariance`: a single-configuration truncated CI space is not preserved
    by active unitary actions, so the full-configuration-space hypothesis cannot be dropped;
  * `fullCI_action_bijective_isometry`: the unitary action on the full configuration space is a
    bijective isometry.
-/

namespace ChemLean.CASSCF

open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】**主定理（CASSCF 活性空间酉不变性）**。设 `M` 是完整 CI 模型，`U` 是活性轨道
酉变换，`H` 是协变变换下的 Hamilton 量，`Ψ` 是组态空间中的波函数。则
1. 变分 CASSCF 能量不变；
2. 对任意可观测量 `A`，协变期望值不变；
3. 波函数范数不变；
4. 诱导的组态空间作用是双射；
5. 协变 Hamilton 量仍自伴。

这些结论共同形式化"完整组态空间包含全部组态，故活性轨道酉旋转只改变轨道表示、不改变
Hilbert 空间中的态与能量"这一核心断言。

[English] **Primary theorem (CASSCF active-space unitary invariance).** Let `M` be a full-CI
model, `U` an active-orbital unitary, `H` a Hamiltonian under covariant transformation, and `Ψ` a
wavefunction in the configuration space. Then
1. the variational CASSCF energy is invariant;
2. for every observable `A`, the covariant expectation value is invariant;
3. the wavefunction norm is invariant;
4. the induced action on the configuration space is a bijection;
5. the covariant Hamiltonian remains self-adjoint.

Together these formalize the core assertion that "the full configuration space contains every
configuration, so an active-orbital unitary rotation changes only the orbital representation, not
the Hilbert-space state or the energy". -/
theorem casscf_activeUnitary_invariance {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (H : CIOperator d) (hH : IsSelfAdjoint H) (Ψ : CIState d) :
    (rayleighEnergy (M.covariant U H) (M.act U Ψ) = rayleighEnergy H Ψ) ∧
    (∀ A : CIOperator d, expectation (M.covariant U A) (M.act U Ψ) = expectation A Ψ) ∧
    (inner ℂ (M.act U Ψ) (M.act U Ψ) = inner ℂ Ψ Ψ) ∧
    Function.Bijective (M.act U) ∧
    IsSelfAdjoint (M.covariant U H) := by
  refine ⟨energy_invariant_of_model M U H Ψ, ?_, ?_, ?_, ?_⟩
  · intro A
    exact observable_equivariance M U A Ψ
  · exact (M.act U).inner_map_map Ψ Ψ
  · exact (M.act U).bijective
  · exact covariant_isSelfAdjoint (M.act U) hH

/-- 【中文】主定理的能量分量：在完整 CI 模型下，任意活性轨道酉变换与协变 Hamilton 量使
变分 CASSCF 能量不变。
[English] The energy component of the primary theorem: under a full-CI model, every
active-orbital unitary together with the covariant Hamiltonian leaves the variational CASSCF
energy invariant. -/
theorem casscf_energy_invariance {m d : ℕ} (M : FullCIModel m d)
    (U : ActiveUnitary m) (H : CIOperator d) (_hH : IsSelfAdjoint H) (Ψ : CIState d) :
    rayleighEnergy (M.covariant U H) (M.act U Ψ) = rayleighEnergy H Ψ :=
  energy_invariant_of_model M U H Ψ

/-- 【中文】完整组态空间上的活性酉作用是双射等距。
[English] The active unitary action on the full configuration space is a bijective isometry. -/
theorem fullCI_action_bijective_isometry (d : ℕ) (U : ActiveUnitary d) :
    Function.Bijective (ciAction d U) ∧
      (∀ Ψ Φ : CIState d, inner ℂ (ciAction d U Ψ) (ciAction d U Φ) = inner ℂ Ψ Φ) :=
  ⟨ciAction_bijective d U, fun Ψ Φ => ciAction_inner d U Ψ Φ⟩

/-- 【中文】活性 1-RDM 的占据数谱在活性轨道酉变换 `Γ ↦ U Γ U†` 下不变。自然轨道本征值
（占据数）是良定义的酉不变量。
[English] The occupation-number spectrum of the active 1-RDM is invariant under the
active-orbital unitary transformation `Γ ↦ U Γ U†`. Natural-orbital eigenvalues (occupation
numbers) are well-defined unitary invariants. -/
theorem naturalOccupation_spectrum_invariance {m : ℕ} (U : ActiveUnitary m)
    (Γ : Matrix (Fin m) (Fin m) ℂ) :
    occupationSpectrum (oneRDMConj U Γ) = occupationSpectrum Γ :=
  occupationSpectrum_invariant U Γ

/-- 【中文】逐轨道对角读出不是酉不变量：对 `diag(2,0)` 作二轨道交换后，`(0,0)` 对角元由
`2` 变为 `0`。因此不能把某一轨道基下的对角元当作与基无关的"活性轨道能量"。
[English] The per-orbital diagonal readout is not a unitary invariant: after swapping the two
orbitals of `diag(2,0)`, the `(0,0)` diagonal entry changes from `2` to `0`. Hence a diagonal
entry in a chosen orbital basis cannot be treated as a basis-independent "active orbital energy".
-/
theorem activeOrbitalEnergy_readout_not_unique :
    (oneRDMConj swapUnitary exampleRDM) (0 : Fin 2) (0 : Fin 2) ≠
      exampleRDM (0 : Fin 2) (0 : Fin 2) :=
  diagonalReadout_not_invariant

/-- 【中文】单组态截断 CI 不被活性酉作用保持：存在一个活性酉变换与一个属于该截断子空间的
态，其旋转后离开该子空间。因此主定理要求的"完整组态空间"假设不可省略。
[English] A single-configuration truncated CI space is not preserved by active unitary actions:
there exist an active unitary and a state in the truncated subspace whose rotated image leaves the
subspace. Hence the "full configuration space" hypothesis of the primary theorem cannot be
omitted. -/
theorem truncatedCI_breaks_invariance :
    ∃ (U : ActiveUnitary 2) (Ψ : CIState 2),
      Ψ ∈ singleConfigSubspace ∧ ciAction 2 U Ψ ∉ singleConfigSubspace :=
  truncatedCI_not_invariant

end

end ChemLean.CASSCF

/- ===== source: right/Proofs.lean ===== -/
/-
  ChemLean.CASSCF — proof aggregator.

  【中文】汇总所有证明模块：酉作用与能量不变性、活性 1-RDM 占据数谱、截断 CI 反例、
  非平凡性见证。
  [English] Aggregates all proof modules: unitary action and energy invariance, the active 1-RDM
  occupation spectrum, the truncated-CI counterexample, and the nontriviality witnesses.
-/

/- ===== source: right/Theory.lean ===== -/
/-
  ChemLean.CASSCF — CASSCF Active-Space Unitary Invariance
  Theory card TH-000215, version 1. Root module of the formalization artifact.

  【中文】本工件形式化理论卡 TH-000215（CASSCF 活性空间酉不变性）。

  **理论陈述**：对 CASSCF$(n,m)$ 波函数，活性空间 $\mathcal A$ 由 $m$ 个正交归一活性轨道
  张成，组态空间包含 $\mathcal A$ 中 $n$ 个活性电子在指定自旋与空间对称性下的全部行列式或
  自旋匹配组态态函数。令 $U$ 为仅作用于 $\mathcal A$ 的任意酉变换，非活性/外部轨道与全部
  Hamilton 矩阵元作协变变换。由于全部允许组态均已包含，活性组态空间在 $U$ 下不变，变分
  CASSCF 能量 $E=\langle\Psi|\hat H|\Psi\rangle/\langle\Psi|\Psi\rangle$ 与收敛波函数
  作为 Hilbert 空间中的态均不变。活性自然轨道可选取为使活性 1-RDM 对角化，但其本征值是
  占据数，而不是唯一定义的活性轨道能量。

  **形式化模型**（详见 `Definitions.lean`）：
  * `ActiveOrbital m` / `CIState d`：有限维复 Hilbert 空间；
  * `FullCIModel m d`：活性轨道酉群到组态空间酉群的幺半群同态 `rep`，编码"完整组态空间
    包含全部组态，任意活性酉旋转诱导组态空间酉变换"；
  * `FullCIModel.act U`：诱导的组态空间酉作用；
  * `FullCIModel.covariant U H = act U · H · (act U)⁻¹`：协变 Hamilton 量；
  * `rayleighEnergy H Ψ`：Rayleigh 商能量；
  * `oneRDMConj U Γ = U Γ U†` 与 `occupationSpectrum Γ`：活性 1-RDM 的变换与占据数谱。

  **主定理**（`ChemLean.CASSCF.casscf_activeUnitary_invariance`）：
  对任意完整 CI 模型 `M`、任意活性酉变换 `U`、任意 Hamilton 量 `H` 与任意态 `Ψ`，
  1. `E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`；
  2. 对任意可观测量 `A`，协变期望值不变；
  3. 范数不变；
  4. `M.act U` 是双射。
  因而完整组态空间在活性酉作用下稳定，能量与 Hilbert 空间态不变。

  **其它结果**：
  * `naturalOccupation_spectrum_invariance`：占据数谱在 `Γ ↦ U Γ U†` 下不变；
  * `activeOrbitalEnergy_readout_not_unique`：逐轨道对角读出不是酉不变量（`diag(2,0)` 的
    交换反例）；
  * `truncatedCI_breaks_invariance`：单组态截断 CI 不被活性酉作用保持，故完整组态空间
    假设不可省；
  * `fullCI_action_bijective_isometry`：完整组态空间上的活性酉作用是双射等距；
  * `casscf_energy_invariance`：主定理的能量分量。

  **未声称 / 范围限制**（详见 `report.json`）：本工件不推导二次量子化意义下的组态空间
  表示（`FullCIModel.rep` 是显式模型字段）；不形式化具体有效 Fock 算子的非唯一性，只形式化
  占据数谱不变与逐轨道读出依赖基这两条可机械检查的断言；不自旋/空间对称性标签的具体构造；
  不涉及活性-非活性或活性-外部旋转；不把 Koopmans 冻结轨道定理用于 CASSCF 活性轨道。
  无 `sorry`、`admit`、自定义 `axiom`、`native_decide` 或 `unsafe`；未全量 `import Mathlib`。

  [English] This artifact formalizes theory card TH-000215 (CASSCF active-space unitary
  invariance).

  **Theory statement**: For a CASSCF$(n,m)$ wavefunction, the active space $\mathcal A$ is
  spanned by $m$ orthonormal active orbitals, and the configuration space contains every
  determinant or spin-adapted configuration state function of $n$ active electrons in
  $\mathcal A$ with the chosen spin and space symmetry. Let $U$ be any unitary transformation
  acting only on $\mathcal A$, with inactive/external orbitals and all Hamiltonian matrix elements
  transformed covariantly. Because every allowed configuration is already included, the active
  configuration space is unchanged by $U$, and the variational CASSCF energy
  $E=\langle\Psi|\hat H|\Psi\rangle/\langle\Psi|\Psi\rangle$ and the converged wavefunction as an
  element of Hilbert space are unchanged. Active natural orbitals may be chosen to diagonalize the
  active 1-RDM, but their eigenvalues are occupation numbers, not uniquely defined active orbital
  energies.

  **Formal model** (see `Definitions.lean`):
  * `ActiveOrbital m` / `CIState d`: finite-dimensional complex Hilbert spaces;
  * `FullCIModel m d`: a monoid homomorphism `rep` from the active-orbital unitary group to the
    unitary group of the configuration space, encoding that the full configuration space contains
    every configuration and every active unitary rotation induces a unitary transformation of the
    configuration space;
  * `FullCIModel.act U`: the induced unitary action on the configuration space;
  * `FullCIModel.covariant U H = act U · H · (act U)⁻¹`: the covariant Hamiltonian;
  * `rayleighEnergy H Ψ`: the Rayleigh-quotient energy;
  * `oneRDMConj U Γ = U Γ U†` and `occupationSpectrum Γ`: the active 1-RDM transformation and its
    occupation-number spectrum.

  **Primary theorem** (`ChemLean.CASSCF.casscf_activeUnitary_invariance`): for every full-CI
  model `M`, every active unitary `U`, every Hamiltonian `H` and every state `Ψ`,
  1. `E(M.covariant U H, M.act U Ψ) = E(H, Ψ)`;
  2. for every observable `A`, the covariant expectation value is invariant;
  3. the norm is invariant;
  4. `M.act U` is a bijection.
  Hence the full configuration space is stable under active unitary actions, and the energy and
  the Hilbert-space state are unchanged.

  **Other results**:
  * `naturalOccupation_spectrum_invariance`: the occupation-number spectrum is invariant under
    `Γ ↦ U Γ U†`;
  * `activeOrbitalEnergy_readout_not_unique`: the per-orbital diagonal readout is not a unitary
    invariant (the swap counterexample on `diag(2,0)`);
  * `truncatedCI_breaks_invariance`: a single-configuration truncated CI space is not preserved
    by active unitary actions, so the full-configuration-space hypothesis cannot be dropped;
  * `fullCI_action_bijective_isometry`: the active unitary action on the full configuration space
    is a bijective isometry;
  * `casscf_energy_invariance`: the energy component of the primary theorem.

  **Non-claims / scope limitations** (see `report.json`): this artifact does not derive the
  second-quantized configuration-space representation (`FullCIModel.rep` is an explicit model
  field); it does not formalize the non-uniqueness of a specific effective Fock operator, only the
  two machine-checkable assertions that the occupation-number spectrum is invariant and that
  per-orbital readouts are basis-dependent; it does not construct spin/spatial symmetry labels
  concretely; it does not treat active–inactive or active–external rotations; and it does not
  apply Koopmans' frozen-orbital theorem to CASSCF active orbitals. There is no `sorry`, `admit`,
  custom `axiom`, `native_decide` or `unsafe`; there is no full `import Mathlib`.
-/

namespace ChemLean.CASSCF

end ChemLean.CASSCF
