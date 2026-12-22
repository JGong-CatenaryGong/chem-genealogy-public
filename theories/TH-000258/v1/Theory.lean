import Definitions
import Statements
import Proofs

/-!
# Electron density from the first-order reduced density matrix (TH-000258, DEN1)

This artifact formalizes the spin-suppressed electron density of an
`N`-electron system as the diagonal of the first-order reduced density matrix
(1-RDM), on the product configuration space `Fin (n + 1) → X` with `N = n + 1`
electrons.  The one-particle position space `X` is an arbitrary measurable
space with measure `μ` (three-dimensional Euclidean space with Lebesgue measure
is the intended special case).

The 1-RDM and its diagonal electron density are

`γ₁(x, x') = (n + 1) ∫ Ψ*(x', y) Ψ(x, y) dy`,
`ρ(x) = γ₁(x, x) = (n + 1) ∫ |Ψ(x, y)|² dy`,

where `y : Fin n → X` runs over all coordinates except the first one.  The main
theorem `DEN1.density_integral_eq_electrons_of_physical` proves the trace
normalization

`∫ ρ(x) dx = n + 1`,

so the prefactor `N = n + 1` makes the density integrate to the electron
number.  The proof factors the `N`-fold product integral through the
distinguished coordinate using Fubini's theorem.

Auxiliary results prove that the diagonal of the 1-RDM equals the density
(`DEN1.oneRDM_diag_eq_density`), that the density is nonnegative, and that the
same integral without the prefactor equals `1`
(`DEN1.densityWithoutPrefactor_integral_eq_one`), isolating the role of the
prefactor `N`.  The finite witness in `Proofs/Witness.lean` is a normalized,
exchange-antisymmetric two-electron wavefunction on four positions whose
density is `1/2` everywhere and integrates to `2`.

The artifact does not formalize the spin-resolved density, and it does not
formalize the statement that the density fails to encode the two-particle
correlations carried by the 2-RDM `γ₂`.

中文摘要：本工件在乘积配置空间 `Fin (n + 1) → X` 上形式化无自旋 N 电子体系
（N = n + 1）的电子密度，即一阶约化密度矩阵的对角元。单粒子位置空间 `X`
为一般可测空间（三维欧氏空间配 Lebesgue 测度是预期特例）。主定理
`DEN1.density_integral_eq_electrons_of_physical` 证明迹归一化
`∫ ρ = n + 1`，即前置因子 N 保证电子密度积分为电子数；证明用 Fubini 定理把
N 重乘积积分分解为对指定坐标与其余坐标的积分。辅助结果证明 1-RDM 对角元等于
电子密度、密度非负、去掉前置因子的积分等于 1，并给出有限配置空间上的归一化
反对称两电子见证。工件不形式化自旋分辨密度，也不形式化“电子密度本身不编码
2-RDM 所携带的二粒子关联”这一陈述。
-/
