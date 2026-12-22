import Definitions
import Statements
import Proofs

/-!
# Second-Order Reduced Density Matrix of a Single Determinant (TH-000264)

This artifact formalizes the Theory Card's explicit single-determinant 2-RDM.

* `RDM2.gamma2` is the complex spin-orbital double sum of direct minus exchange
  products; `RDM2.realGamma2` is the real-orbital double sum.
* `RDM2.gamma1` and `RDM2.realGamma1` are the associated 1-RDM kernels.
* The primary theorem `RDM2.secondOrderReducedDensityMatrix_main` proves that the
  single-determinant 2-RDM factorizes as the antisymmetrized product of the
  1-RDM, so its second-order cumulant vanishes (no correlation beyond exchange);
  it also proves exchange antisymmetry, Hermiticity, the off-diagonal sum form
  obtained after the `i = j` terms cancel, and nonnegativity of the diagonal
  pair density.
* `RDM2.secondOrderReducedDensityMatrix_real_main` gives the real-orbital
  version and proves that the complex formula restricts to the real formula.
* `RDM2.witness_gamma2_nonzero` and `RDM2.witness_realGamma2_nonzero` are
  concrete two-orbital witnesses with nonzero 2-RDM values.

The N-particle Slater determinant and the reduction integral are not
constructed; the card's explicit sum is taken as the definition of the 2-RDM.
No electron-electron energy expression or Hartree–Fock exchange-energy integral
is formalized.

本工件形式化 Theory Card 给出的单行列式二阶约化密度矩阵。

* `RDM2.gamma2` 是复自旋轨道的直接项减交换项二重和；`RDM2.realGamma2` 是实轨道二重和。
* `RDM2.gamma1` 与 `RDM2.realGamma1` 是相应的 1-RDM 核。
* 主定理 `RDM2.secondOrderReducedDensityMatrix_main` 证明单行列式 2-RDM 分解为
  1-RDM 的反对称化乘积，从而二阶累积量为零（不含交换以外的相关）；同时证明
  交换反对称性、厄米性、`i=j` 项相消后的非对角和形式，以及对角电子对密度的非负性。
* `RDM2.secondOrderReducedDensityMatrix_real_main` 给出实轨道版本，并证明复公式
  限制到实公式。
* `RDM2.witness_gamma2_nonzero` 与 `RDM2.witness_realGamma2_nonzero` 是具体的
  两轨道见证，具有非零 2-RDM 值。

本工件不构造 $N$ 粒子 Slater 行列式或约化积分；卡片给出的显式求和作为 2-RDM 的定义。
本工件不形式化电子-电子能量表达式或 Hartree–Fock 交换能积分。
-/
