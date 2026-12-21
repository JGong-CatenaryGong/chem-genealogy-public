import Definitions
import Statements
import Proofs

/-!
# First-Order Reduced Density Matrix (1-RDM), TH-000256

This artifact defines the basis-independent real-space kernel
`RDM1.gamma1`, its real diagonal `RDM1.electronDensity`, and finite-basis matrix
and contraction interfaces.  The primary theorem
`RDM1.firstOrderReducedDensityMatrix_main` proves the diagonal identity,
pointwise nonnegativity, electron-number normalization, equivalence of dual-basis
and inverse-overlap contractions for complex Hermitian overlap matrices, and the
orthonormal reduction.  `RDM1.canonicalDual_biorthogonal` separately proves the
dual relation under explicit pairwise-product integrability and overlap
invertibility assumptions.

No theorem identifies an incomplete finite-basis represented kernel with the
exact full-space kernel.  No two-particle correlation or electronic-energy
expression is introduced.  Position coordinates are abstract, so including spin
in the coordinate type gives the corresponding spin-resolved interface.  Numerical
units are recorded by `RDM1.quantityConvention`: lengths in bohr, the kernel and
density in `bohr⁻³`, and energies in hartree if later assigned; no energy value is
assigned here.

本工件定义不依赖基组的实空间核 `RDM1.gamma1`、实对角密度
`RDM1.electronDensity` 以及有限基组矩阵和收缩接口。主定理
`RDM1.firstOrderReducedDensityMatrix_main` 证明对角恒等式、逐点非负性、电子数归一化、
复厄米重叠矩阵下对偶基与逆重叠矩阵收缩的等价性，以及正交归一化简。
`RDM1.canonicalDual_biorthogonal` 在显式两两乘积可积与重叠矩阵可逆条件下证明对偶关系。

本工件不把不完备有限基组表示核等同于精确全空间核，不引入二粒子关联或电子能量表达式。
坐标类型保持抽象，将自旋并入坐标即得到自旋分辨接口。`RDM1.quantityConvention`
记录原子单位约定：长度为 bohr，核与密度为 `bohr⁻³`；若以后赋予能量数值则使用 hartree，
本工件未赋予任何能量数值。
-/
