/-
  ChemLean relation — TH-000051 (nondegenerate perturbation theory) vs
  TH-000172 (Weyl's inequality for Hermitian Hamiltonians).

  Bridge layer: the right-hand artifact represents the unperturbed Hamiltonian
  `H₀` and the perturbation `H'` as Hermitian matrices `A`, `B` on
  `Fin N → ℂ`; the left-hand artifact works with abstract complex linear maps
  `H0`, `V` on a complex inner-product space.  The identification used below is
  the standard matrix representation `Matrix.toEuclideanLin`; a Hermitian matrix
  then yields a self-adjoint (symmetric) linear map, which is exactly the
  left-hand hypothesis `V.IsSymmetric`.

  桥接层：右工件把 `H₀`、`H'` 表示为 `Fin N → ℂ` 上的 Hermitian 矩阵 `A`、`B`；
  左工件使用复内积空间上的抽象复线性映射 `H0`、`V`。下面用标准矩阵表示
  `Matrix.toEuclideanLin` 作识别；Hermitian 矩阵给出自伴（对称）线性映射，
  这正是左工件的假设 `V.IsSymmetric`。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate

namespace ChemRelation

/-- The right-hand theory's perturbation matrix, viewed as a complex linear map
on `EuclideanSpace ℂ (Fin N)`.

  右工件的微扰矩阵，视为 `EuclideanSpace ℂ (Fin N)` 上的复线性映射。 -/
noncomputable def perturbationOp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  B.toEuclideanLin

/-- The right-hand theory's unperturbed Hamiltonian matrix, viewed as a complex
linear map.

  右工件的未微扰哈密顿量矩阵，视为复线性映射。 -/
noncomputable def hamiltonianOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  A.toEuclideanLin

/-- **Bridge premise.**  The right-hand Hermiticity hypothesis for the
perturbation is exactly the left-hand self-adjointness hypothesis for the
associated linear map.

  **桥前提。** 右工件对微扰的 Hermitian 假设，恰好是左工件对相应线性映射的
  自伴假设。 -/
def bridgePremise {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (perturbationOp B).IsSymmetric

/-- The bridge premise is discharged by the standard matrix representation:
a Hermitian matrix is a self-adjoint linear map.

  桥前提由标准矩阵表示消解：Hermitian 矩阵是自伴线性映射。 -/
theorem bridgePremise_of_isHermitian {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) : bridgePremise B :=
  ChemLean.WeylHerm.toSymm hB

/-- **Symbol mapping.**  The left-hand first-order energy of the perturbation
`B` in the unperturbed state `b n` is the Rayleigh quotient of `B` at `b n`.

  **符号映射。** 左工件中微扰 `B` 在未微扰态 `b n` 中的一级能量，就是 `B`
  在 `b n` 处的 Rayleigh 商。 -/
noncomputable def mapFirstOrder {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (n : Fin N) : ℂ :=
  NDPT.firstOrderEnergy (perturbationOp B) b n

/-- The mapped first-order energy is the diagonal matrix element of `B`.

  映射后的一级能量是 `B` 的对角矩阵元。 -/
theorem mapFirstOrder_eq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (n : Fin N) :
    mapFirstOrder B b n = ⟪b n, B.toEuclideanLin (b n)⟫_ℂ := rfl

end ChemRelation
