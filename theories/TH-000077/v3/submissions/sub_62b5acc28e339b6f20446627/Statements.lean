/-
  Theory TH-000077 — Harmonic Normal Modes and Zero-Point Energy
  Public statements module.

  The model data are fixed in `Definitions.lean`: the mass-weighted nuclear
  Hessian `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)` at a stationary
  geometry, the spectrum `λ_k = ω_k²` of `D`, the mode counting
  `nModes = 3N - nRigid`, the frequency `ν = ω/(2π)` and the wavenumber
  `ν̃ = ω/(2πc)`, and the two displayed forms of the zero-point energy.  The
  public results are:

  * `HARMVIB.zpe_harmonic_sum`: for a physical mode set `t` inside any larger
    mode set `s` whose remaining modes are zero-frequency rigid motions,
    `½ Σ_k ħ ω_k` over `s` equals `½ h c Σ_k ν̃_k` over `t`;
  * `HARMVIB.zpeAngular_eq_zpeWavenumber`: the two displayed forms of `E_ZPE`
    agree on every mode set;
  * `HARMVIB.zpeAngular_subset_of_rigid`: adjoining or removing zero-frequency
    rigid motions does not change `E_ZPE`;
  * `HARMVIB.zpeAngular_eq_sum_half_quantum`: `E_ZPE` is the sum of one-half
    quantum per vibrational mode;
  * `HARMVIB.zpeAngular_nonneg`, `HARMVIB.zpeAngular_mono`,
    `HARMVIB.zpeAngular_pos_of_pos_mode`: sign and monotonicity properties of
    `E_ZPE` for nonnegative frequencies;
  * `HARMVIB.zpe_spectrum_dual_form`: the two forms agree on the full physical
    spectrum of a model;
  * `HARMVIB.dof_decomposition`, `HARMVIB.nModes_nonlinear`,
    `HARMVIB.nModes_linear`, `HARMVIB.nModes_linear_eq_nonlinear_add_one`,
    `HARMVIB.nRigid_nonlinear`, `HARMVIB.nRigid_linear`: the mode counting
    `3N-6` (nonlinear) and `3N-5` (linear) and its degree-of-freedom meaning;
  * `HARMVIB.wavenumber_eq_harmonicFrequency_div_c`,
    `HARMVIB.harmonicFrequency_nonneg`, `HARMVIB.wavenumber_nonneg`,
    `HARMVIB.wavenumber_smul`: the conversion between `ω`, `ν` and `ν̃`;
  * `HARMVIB.massWeightedHessian_eq_factor`, `HARMVIB.massWeightedHessian_symm`:
    the mass weighting and the symmetry inherited from the Cartesian Hessian;
  * `HARMVIB.eig_eq_zero_iff_omega_eq_zero`: zero eigenvalues of `D` are
    exactly the zero-frequency rigid motions.

  The results concern the mass-weighted harmonic model only.  They do not
  assert that a real molecule is harmonic, they do not derive the
  eigen-decomposition of `D` (the spectrum is supplied as data), and they do
  not claim anything about anharmonic or coupled-mode corrections.

  理论卡 TH-000077 —— 谐振简正模式与零点能，公开陈述模块。

  模型数据由 `Definitions.lean` 固定：驻点几何处的质量加权核 Hessian
  `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)`、`D` 的谱 `λ_k = ω_k²`、模式计数
  `nModes = 3N - nRigid`、频率 `ν = ω/(2π)` 与波数 `ν̃ = ω/(2πc)`，以及零点能的两种
  写法。公开结果为：

  * `HARMVIB.zpe_harmonic_sum`：对物理模式集合 `t` 与任何更大的模式集合 `s`（多出的
    模式均为零频刚体运动），`s` 上的 `½ Σ_k ħ ω_k` 等于 `t` 上的 `½ h c Σ_k ν̃_k`；
  * `HARMVIB.zpeAngular_eq_zpeWavenumber`：零点能两种写法在任意模式集合上一致；
  * `HARMVIB.zpeAngular_subset_of_rigid`：加入或去掉零频刚体运动不改变 `E_ZPE`；
  * `HARMVIB.zpeAngular_eq_sum_half_quantum`：`E_ZPE` 是每个振动模式半个能量量子的
    总和；
  * `HARMVIB.zpeAngular_nonneg`、`HARMVIB.zpeAngular_mono`、
    `HARMVIB.zpeAngular_pos_of_pos_mode`：频率非负时 `E_ZPE` 的符号与单调性；
  * `HARMVIB.zpe_spectrum_dual_form`：在模型的完整物理谱上两种写法一致；
  * `HARMVIB.dof_decomposition`、`HARMVIB.nModes_nonlinear`、
    `HARMVIB.nModes_linear`、`HARMVIB.nModes_linear_eq_nonlinear_add_one`、
    `HARMVIB.nRigid_nonlinear`、`HARMVIB.nRigid_linear`：模式计数 `3N-6`（非线性）与
    `3N-5`（线性）及其自由度含义；
  * `HARMVIB.wavenumber_eq_harmonicFrequency_div_c`、
    `HARMVIB.harmonicFrequency_nonneg`、`HARMVIB.wavenumber_nonneg`、
    `HARMVIB.wavenumber_smul`：`ω`、`ν` 与 `ν̃` 之间的换算；
  * `HARMVIB.massWeightedHessian_eq_factor`、`HARMVIB.massWeightedHessian_symm`：
    质量加权以及从笛卡尔 Hessian 继承的对称性；
  * `HARMVIB.eig_eq_zero_iff_omega_eq_zero`：`D` 的零本征值恰好是零频刚体运动。

  这些结果只涉及质量加权谐振模型。它们不断言真实分子是谐振的，不推导 `D` 的本征分解
  （谱作为数据给出），也不声称任何关于非谐或模式耦合修正的结论。
-/
import Proofs
