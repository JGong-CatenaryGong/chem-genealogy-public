import Proofs.Algebra
import Proofs.Residue
import Proofs.MatrixExp
import Proofs.Uniqueness

/-!
# Proofs for the Bateman decay-chain model

理论卡 TH-000137 的证明组织为三层：`Proofs.Algebra` 证明 Lagrange 单位分解与留数交错和为零；
`Proofs.Residue` 证明留数求和满足链式平衡方程、插入恒等式与初值条件；
`Proofs.MatrixExp` 证明下双对角矩阵的矩阵指数解。具体非平凡性检查见
`Proofs/Nontriviality.lean`。

The proofs of theory card TH-000137 are organised in three layers: `Proofs.Algebra`
contains the Lagrange partition of unity and the vanishing alternating residue sum,
`Proofs.Residue` the chain balance equations, the insertion identity and the initial
conditions for the residue sum, `Proofs.MatrixExp` the matrix-exponential solution
of the lower bidiagonal decay matrix, and `Proofs.Uniqueness` the scalar uniqueness
argument that bridges the residue solution with the matrix-exponential flow.
Concrete non-triviality checks live in `Proofs/Nontriviality.lean`.
-/
