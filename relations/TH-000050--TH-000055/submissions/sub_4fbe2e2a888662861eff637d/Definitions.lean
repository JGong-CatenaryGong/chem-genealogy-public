/-
  ChemRelation — bridge definitions for the relation between
  TH-000050 Linear Variation Method (Rayleigh–Ritz) and TH-000055
  Hückel Molecular-Orbital Theory.

  【中文】本文件定义两侧接口之间的显式桥。候选空间是三维实 π 空间上的
  “正交归一 LCAO 基 + Hückel 有效哈密顿量”模型：
  * 左端试探基 `F` 取代数恒等矩阵（等价于 Hückel 的零重叠近似 $S_{ij}=\delta_{ij}$）；
  * 左端精确哈密顿量 `A` 取 Hückel 矩阵 $\alpha 1+\beta A_{\text{chain}}$；
  * 于是左端的 $H_{ij}=\langle f_i|A|f_j\rangle$ 恰是 Hückel 矩阵元，左端久期矩阵
    $H-ES$ 恰是 Hückel 的 $H-E\,1$。
  这三条是桥前提，作为结构 `RitzHückelBridge` 的字段显式保留，而不是公理。
  我们不声称 Hückel 有效哈密顿量等于真实分子哈密顿量；桥只在模型内部成立。

  【English】This file defines the explicit bridge between the two interfaces.
  The candidate space is the three-dimensional real π-space model
  "orthonormal LCAO basis + Hückel effective Hamiltonian":
  * the left trial basis `F` is the identity matrix (equivalent to Hückel's
    zero-overlap approximation $S_{ij}=\delta_{ij}$);
  * the left exact Hamiltonian `A` is the Hückel matrix
    $\alpha 1+\beta A_{\text{chain}}$;
  * consequently the left $H_{ij}=\langle f_i|A|f_j\rangle$ is exactly the
    Hückel matrix element and the left secular matrix $H-ES$ is exactly
    Hückel's $H-E\,1$.
  These are bridge premises, kept as explicit fields of `RitzHückelBridge`,
  never as axioms.  We do not claim that the Hückel effective Hamiltonian
  equals the true molecular Hamiltonian; the bridge is internal to the model.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace ChemRelation

/-- 【中文】桥的规范试探基：三维 π 空间上的恒等矩阵，即一组正交归一基。
等价于 Hückel 的零重叠近似 $S_{ij}=\delta_{ij}$。

[English] The canonical trial basis of the bridge: the identity matrix on the
three-dimensional π space, i.e. an orthonormal basis.  This is equivalent to
Hückel's zero-overlap approximation $S_{ij}=\delta_{ij}$. -/
def ritzBasis : LinearVariation.BasisFunctions 3 3 := 1

/-- 【中文】桥的规范哈密顿量：把 Hückel 矩阵 `HMO.chain3 P` 本身视为三维 π
空间上的精确哈密顿量。这是一个模型内部识别，不是从第一性原理导出的等式。

[English] The canonical Hamiltonian of the bridge: the Hückel matrix
`HMO.chain3 P` itself, regarded as the exact Hamiltonian on the
three-dimensional π space.  This is a model-internal identification, not an
identity derived from first principles. -/
noncomputable def ritzHamiltonian (P : HMO.HückelParameters) :
    LinearVariation.ExactHamiltonian 3 :=
  HMO.chain3 P

/-- 【中文】桥前提 B1：在规范试探基下，左端哈密顿矩阵
$H_{ij}=\langle f_i|A|f_j\rangle$ 等于 Hückel 矩阵 `chain3 P`。

[English] Bridge premise B1: in the canonical trial basis, the left endpoint's
Hamiltonian matrix $H_{ij}=\langle f_i|A|f_j\rangle$ equals the Hückel matrix
`chain3 P`. -/
theorem hamiltonianMatrix_ritz (P : HMO.HückelParameters) :
    LinearVariation.hamiltonianMatrix (ritzHamiltonian P) ritzBasis = HMO.chain3 P := by
  simp [LinearVariation.hamiltonianMatrix, ritzHamiltonian, ritzBasis]

/-- 【中文】桥前提 B2：在规范试探基下，左端重叠矩阵
$S_{ij}=\langle f_i|f_j\rangle$ 等于单位矩阵，即 Hückel 的零重叠近似。

[English] Bridge premise B2: in the canonical trial basis, the left endpoint's
overlap matrix $S_{ij}=\langle f_i|f_j\rangle$ equals the identity, i.e.
Hückel's zero-overlap approximation. -/
theorem overlapMatrix_ritz :
    LinearVariation.overlapMatrix ritzBasis = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [LinearVariation.overlapMatrix, ritzBasis]

/-- 【中文】Hückel 矩阵是对称的，因此可以作为左端的精确哈密顿量 `A` 使用
（左端要求 `A.IsSymm`）。这是桥前提 B3，由右端的一般对称性引理给出。

[English] The Hückel matrix is symmetric, so it can serve as the left
endpoint's exact Hamiltonian `A` (which requires `A.IsSymm`).  This is bridge
premise B3, supplied by the right endpoint's general symmetry lemma. -/
theorem isSymm_ritz (P : HMO.HückelParameters) : (ritzHamiltonian P).IsSymm := by
  have h := HMO.hückelMatrix_symm P (A := HMO.chain3Adjacency) HMO.chain3_isHückelAdjacency
  simpa [Matrix.IsSymm, ritzHamiltonian, HMO.chain3] using h

/-- 【中文】显式桥记录：左端哈密顿量 `A`、试探基 `F` 与右端 Hückel 参数 `P`
之间的两条矩阵识别（$H_{ij}$ 与 $S_{ij}$）以及自伴性。所有非平凡桥前提都是
结构字段，可在定理中逐个解包。

[English] Explicit bridge record: the two matrix identifications
($H_{ij}$ and $S_{ij}$) between the left Hamiltonian `A`, trial basis `F` and
right Hückel parameters `P`, together with self-adjointness.  Every
nontrivial bridge premise is a structure field and can be unpacked in proofs. -/
structure RitzHückelBridge where
  /-- Hückel parameters of the right endpoint. -/
  P : HMO.HückelParameters
  /-- Exact Hamiltonian of the left endpoint. -/
  A : LinearVariation.ExactHamiltonian 3
  /-- Trial basis of the left endpoint. -/
  F : LinearVariation.BasisFunctions 3 3
  /-- Bridge premise B1: $H_{ij}=\langle f_i|A|f_j\rangle$ is the Hückel matrix. -/
  hH : LinearVariation.hamiltonianMatrix A F = HMO.chain3 P
  /-- Bridge premise B2: $S_{ij}=\langle f_i|f_j\rangle$ is the identity. -/
  hS : LinearVariation.overlapMatrix F = (1 : Matrix (Fin 3) (Fin 3) ℝ)
  /-- Bridge premise B3: `A` is self-adjoint (symmetric in the real model). -/
  hA : A.IsSymm

/-- 【中文】规范桥实例：`A = chain3 P`、`F = 1`。三条桥前提都由定义与右端的
对称性引理直接验证，因此桥不是空的。

[English] The canonical bridge instance: `A = chain3 P`, `F = 1`.  All three
bridge premises are verified directly from the definitions and the right
endpoint's symmetry lemma, so the bridge is non-empty. -/
noncomputable def canonicalBridge (P : HMO.HückelParameters) : RitzHückelBridge where
  P := P
  A := ritzHamiltonian P
  F := ritzBasis
  hH := hamiltonianMatrix_ritz P
  hS := overlapMatrix_ritz
  hA := isSymm_ritz P

end ChemRelation
