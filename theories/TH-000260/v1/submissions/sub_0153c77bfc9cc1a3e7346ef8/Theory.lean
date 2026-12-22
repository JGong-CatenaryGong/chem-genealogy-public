import Definitions
import Statements
import Proofs

/-!
# TH-000260 · T-RDM: 由一阶约化密度矩阵给出的动能 / Kinetic Energy from the 1-RDM

本工件形式化理论卡 TH-000260（kernel-1.0.0，toolchain `lean-4.36.0-mathlib-v4.36.0`）。

## 主要内容 / Main content

* **定义与模型**（`Definitions.lean`）：三维欧氏空间 `Spatial`（bohr）与自旋指标 `Spin = Fin 2`；
  归一化、反对称波函数结构 `TRDM.ElectronWavefunction`；自旋隐式求和写成对角自旋求和的 1-RDM
  `TRDM.gamma1` / `TRDM.oneRDM` 与 2-RDM `TRDM.gamma2`；电子密度 `TRDM.electronDensity` 与电子对密度
  `TRDM.pairDensity`；第一宗量 Laplacian 对角极限 `TRDM.laplacianFirstDiag`；卡片形式动能泛函
  `TRDM.kineticEnergyFromRDM`、Dirichlet 形式 `TRDM.dirichletEnergyFromRDM`、波函数动能
  `TRDM.wavefunctionKineticEnergy`；补充说明中的 `V_ne`、`V_ee`、`V_nn`、`E_elec`、`E_total`
  以及原子单位约定 `TRDM.atomicUnitsConvention`（复用 `ChemLean.Kernel.QuantityConvention`）。

* **主定理与非平凡结果**（`Statements.lean` 与 `Proofs/`）：
  * `TRDM.kineticEnergyFrom1RDM_main`（`primary_declaration`）：主汇总定理（对角密度非负与恒等、
    电子数迹 `∫ρ = N`、Laplacian 动能经分部积分等于 Dirichlet 形式）；
  * `TRDM.kineticEnergyFromRDM_eq_dirichletEnergyFromRDM`：一般核的 Laplacian–Dirichlet 分部积分恒等式；
  * `TRDM.orbitalMixture_kineticEnergy_eq_real_nonneg`：占据权重非负的轨道混合 1-RDM 的动能
    为实数且非负（自然轨道/平均场情形）；
  * `TRDM.wavefunctionKineticEnergy_congr_of_oneRDM_eq`：动能只依赖 1-RDM（γ₁ 同则动能同）；
  * `TRDM.totalEnergy_congr_of_rdm_eq` / `TRDM.electronicEnergy_congr_of_rdm_eq`：固定核下电子/总能量
    由 1-RDM 与 2-RDM 共同确定；`TRDM.totalEnergy_eq_T_Vne_Vee_Vnn` 给出能量分解式；
  * 非平凡性见证：`TRDM.exists_wavefunction_kineticEnergy_pos_and_electronNumber`（存在归一化反对称
    高斯波函数使其动能严格为正且电子数积分为 1），`TRDM.gaussianKernel_kineticEnergy_strict_pos`
    与 `TRDM.kineticEnergyFromRDM_not_constant`（动能泛函非常数）。

This artifact formalizes Theory Card TH-000260 over kernel-1.0.0 and mathlib v4.36.0. Kinetic
energy is expressed by Mathlib's Laplacian on the first slot of the 1-RDM evaluated on the diagonal,
integrated over three-dimensional space in atomic units. The primary theorem is a substantive
analytic result (whole-space integration by parts plus normalization and diagonal-density
identities), not a definitional unfolding, and non-vacuity is certified by an explicit normalized,
antisymmetric Gaussian wavefunction with strictly positive kinetic energy.
-/
