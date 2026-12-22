import Definitions
import Statements
import Proofs

/-!
# Electron Pair Density from the Second-Order Reduced Density Matrix (TH-000259)

This artifact formalizes the Theory Card's pair density for an `N`-electron wavefunction
with spin suppressed.  The one-particle coordinate type `X` and measure `μ` are abstract;
they may be instantiated by `ℝ³` with Lebesgue measure (spin-suppressed) or by a coordinate
space including spin.

Main objects and results:

* `PDEN2.withPair` inserts the two distinguished electron coordinates in the first two
  slots and the remaining `N-2` coordinates afterwards.
* `PDEN2.twoRDM` is the second-order reduced density matrix kernel
  `γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`.
* `PDEN2.pairDensity` is its diagonal `γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`, and
  `PDEN2.twoRDM_diag_eq_pairDensity` proves the diagonal identification.
* `PDEN2.pairDensity_integral_eq` proves
  `∫∫ γ₂(r₁,r₂) dr₁ dr₂ = N(N-1) = orderedPairCount (n+2)` for a normalized, measurable,
  antisymmetric wavefunction.
* `PDEN2.pairDensityE_integral_eq` is the same result as an extended nonnegative integral,
  requiring no extra integrability assumptions beyond normalization.
* `PDEN2.uniquePairCount_two_mul` proves `2 * uniquePairCount N = orderedPairCount N`,
  so the double integral is twice the number of unique pairs.
* `PDEN2.witnessPsi` is an explicit normalized antisymmetric two-electron witness on
  `Fin 4` with counting measure; applying the main theorem gives integral value `2`.

本工件形式化理论卡中忽略自旋的 `N` 电子波函数的电子对密度。单电子坐标类型 `X` 与测度
`μ` 保持抽象；可实例化为带 Lebesgue 测度的 `ℝ³`（忽略自旋），也可实例化为包含自旋的
坐标空间。

主要对象与结果：

* `PDEN2.withPair` 把两个指定电子坐标放在前两个位置，其余 `N-2` 个坐标放在其后。
* `PDEN2.twoRDM` 是二阶约化密度矩阵核
  `γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`。
* `PDEN2.pairDensity` 是它的对角元 `γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`；
  `PDEN2.twoRDM_diag_eq_pairDensity` 证明对角恒等式。
* `PDEN2.pairDensity_integral_eq` 证明：对归一、可测、反对称的波函数，
  `∫∫ γ₂(r₁,r₂) dr₁ dr₂ = N(N-1) = orderedPairCount (n+2)`。
* `PDEN2.pairDensityE_integral_eq` 是同一结果的扩展非负积分版本，除归一化外不需要额外
  可积性假设。
* `PDEN2.uniquePairCount_two_mul` 证明 `2 * uniquePairCount N = orderedPairCount N`，
  因此二重积分等于唯一电子对数的两倍。
* `PDEN2.witnessPsi` 是 `Fin 4` 上带计数测度的显式归一反对称两电子见证；代入主定理得
  积分值 `2`。
-/
