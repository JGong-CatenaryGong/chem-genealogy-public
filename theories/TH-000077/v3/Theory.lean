/-
  Theory TH-000077 — Harmonic Normal Modes and Zero-Point Energy
  Root module.

  The card states that harmonic vibrational analysis diagonalizes the
  mass-weighted nuclear Hessian to obtain normal modes and frequencies, and
  that the zero-point energy is the sum of one-half quantum per vibrational
  mode.  This artifact formalises the card's objects and claims:

  * the mass-weighted Hessian
    `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)` at a stationary geometry,
    its factorization `m_i^{-1/2} m_j^{-1/2}` and the symmetry inherited from
    the Cartesian Hessian;
  * the spectrum `λ_k = ω_k²` of `D` together with the fact that each `λ_k` is
    an eigenvalue of `D` with a nonzero displacement pattern;
  * the harmonic frequency `ν_k = ω_k/(2π)` and the wavenumber
    `ν̃_k = ω_k/(2πc)` with `ν̃_k = ν_k/c`;
  * the mode counting `3N-6` for a nonlinear and `3N-5` for a linear `N`-atom
    molecule, and the fact that physical modes plus removed rigid motions
    exhaust the `3N` Cartesian nuclear degrees of freedom;
  * the zero-point energy in both displayed forms
    `E_ZPE = ½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`, its sign and monotonicity
    properties, and the fact that the sum may be taken over any mode set whose
    extra modes are zero-frequency rigid motions.

  The formalisation is restricted to the mass-weighted harmonic model.  The
  eigen-decomposition of `D` is supplied as data rather than derived from a
  spectral theorem, the sign convention `ω_k ≥ 0` and the convention
  `ħ = h/(2π)` are kept as explicit hypotheses or structure fields, and the
  lower bounds `N ≥ 2` (linear) and `N ≥ 3` (nonlinear) are explicit
  hypotheses of the counting results.  Nothing is claimed about anharmonic
  corrections, mode coupling, or real molecules.

  理论卡 TH-000077 —— 谐振简正模式与零点能，根模块。

  理论卡指出：谐振振动分析通过对质量加权核 Hessian 对角化得到简正模式与频率，零点能
  是每个振动模式半个能量量子的总和。本工件形式化卡片的对象与结论：

  * 驻点几何处的质量加权 Hessian
    `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)`、其因子分解
    `m_i^{-1/2} m_j^{-1/2}`，以及从笛卡尔 Hessian 继承的对称性；
  * `D` 的谱 `λ_k = ω_k²`，以及每个 `λ_k` 都是 `D` 的本征值并带有非零位移模式；
  * 谐振频率 `ν_k = ω_k/(2π)` 与波数 `ν̃_k = ω_k/(2πc)`，且 `ν̃_k = ν_k/c`；
  * 非线性 N 原子分子 `3N-6` 个模式、线性分子 `3N-5` 个模式的计数，以及物理模式与
    被去除的刚体运动恰好分完 `3N` 个笛卡尔核自由度；
  * 零点能的两种写法 `E_ZPE = ½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`、其符号与单调性，以及
    求和可以取在任意模式集合上（只要多出的模式是零频刚体运动）。

  形式化限于质量加权谐振模型。`D` 的本征分解作为数据给出而不由谱定理推导；符号约定
  `ω_k ≥ 0` 与约定 `ħ = h/(2π)` 显式保留为假设或结构字段；计数结果中的下界 `N ≥ 2`
  （线性）与 `N ≥ 3`（非线性）是显式假设。本工件不声称任何关于非谐修正、模式耦合或
  真实分子的结论。
-/
import Definitions
import Proofs
import Statements
