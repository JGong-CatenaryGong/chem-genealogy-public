/-
  TH-000142 — Reciprocal Lattice and the Laue Diffraction Condition (RECIP)

  Root module.

  For a primitive basis `a_1,a_2,a_3` with oriented volume `V_c > 0`, the
  artifact defines the card's reciprocal basis
  `b_i = (2π/V_c)(a_j × a_k)`, lattice vectors `R = Σ n_i a_i`, reciprocal
  vectors `G = Σ h_i b_i`, and the plane-wave phase `exp(i G · R)`.

  The main theorem `RECIP.reciprocal_lattice_theorem` proves
  `a_i · b_j = 2π δ_ij`, `exp(i G · R) = 1`, and, for elastic scattering with
  `q = k_f-k_i = G`, the identities
  `|G| = 2|k_i| sin θ = 4π sin θ/λ`.  With `d_{hkl} = 2π/|G|` it obtains
  `λ = 2 d_{hkl} sin θ`; integer multiples `n G` remain reciprocal and satisfy
  `n λ = 2 d_{hkl} sin θ` for positive order `n`.

  The structure `PrimitiveBasis` exports `V_c > 0`.  `ElasticScattering`
  exports `λ > 0` and both equal wavevector norms.  `BraggAngle` exports
  `0 ≤ θ ≤ π/2` and `angle k_i k_f = 2θ`.  The Bragg results additionally
  require `G` to be reciprocal and `G ≠ 0`; these are explicit theorem
  hypotheses, not hidden typeclass assumptions.

  理论卡编号 TH-000142 —— 倒易点阵与 Laue 衍射条件（RECIP），根模块。

  对取向体积 `V_c > 0` 的原胞基 `a_1,a_2,a_3`，工件定义理论卡的倒易基
  `b_i = (2π/V_c)(a_j × a_k)`、点阵矢量 `R = Σ n_i a_i`、倒易矢量
  `G = Σ h_i b_i` 以及平面波相位 `exp(i G · R)`。

  主定理 `RECIP.reciprocal_lattice_theorem` 证明 `a_i · b_j = 2π δ_ij`、
  `exp(i G · R) = 1`；对 `q = k_f-k_i = G` 的弹性散射证明
  `|G| = 2|k_i| sin θ = 4π sin θ/λ`。取 `d_{hkl} = 2π/|G|` 得到
  `λ = 2 d_{hkl} sin θ`；整数倍 `n G` 仍是倒易矢量，并对正阶数 `n` 满足
  `n λ = 2 d_{hkl} sin θ`。

  结构 `PrimitiveBasis` 导出 `V_c > 0`；`ElasticScattering` 导出 `λ > 0`
  与两个波矢的等模条件；`BraggAngle` 导出 `0 ≤ θ ≤ π/2` 及
  `angle k_i k_f = 2θ`。Bragg 结果还显式要求 `G` 为倒易矢量且 `G ≠ 0`；
  这些均为定理假设，而非隐藏的 typeclass 假设。
-/

import Statements
