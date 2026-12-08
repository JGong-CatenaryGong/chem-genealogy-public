/-
  TH-000051 — Nondegenerate Perturbation Theory (NDPT)
  Root module.

  The theory card states the Rayleigh–Schrödinger (RS) expansion for a
  nondegenerate unperturbed level `E_n⁰` with normalized eigenfunction
  `ψ_n⁰`: the first-order energy is the expectation `⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`, the
  second-order energy is the sum `Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|²/(E_n⁰-E_m⁰)`,
  and the first-order wavefunction is
  `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`.  The expansion is
  meaningful when the matrix elements are small compared with the level
  spacings.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model and the notation: the perturbation
    matrix element `matrixElement V b m n = ⟪b m, V (b n)⟫`, the level gap
    `levelGap E n m = E n - E m`, the first-order energy `firstOrderEnergy`
    and its real part `firstOrderShift`, the second-order energy
    `secondOrderEnergy`, the first-order wavefunction `firstOrderState`, the
    nondegeneracy predicate `NondegenerateAt`, and the kernel-interface
    packaging `perturbationInterface` with
    `ChemLean.Kernel.PerturbationInterface`.
  * `Proofs.lean` proves the mathematics: for self-adjoint `V` the first-order
    expectation is real (`firstOrderEnergy_im_zero`,
    `firstOrderEnergy_eq_shift`); the first-order state is orthogonal to the
    unperturbed state (`firstOrderState_orthogonal`); it solves the
    first-order equation (`firstOrder_equation`); the second-order sum equals
    the expectation of `Ĥ′` in the first-order state
    (`secondOrderEnergy_eq_inner`, `secondOrderEnergy_eq_inner_perturbation`);
    the ground-state second-order shift is non-positive
    (`secondOrderEnergy_nonpos_ground`); and the small-coupling bound
    (`secondOrderEnergy_abs_le_of_small`) makes quantitative the card's
    smallness hypothesis.  An explicit two-level model
    (`twoLevel_secondOrderEnergy = -1`, `twoLevel_firstOrderState = -ψ₁⁰`) is
    provided for non-triviality checks.
  * `Statements.lean` states the card-level capstone
    `rayleigh_schrodinger_expansion`, the ground-state and small-coupling
    consequences, and the concrete two-level instantiations
    `twoLevel_rayleigh_schrodinger`, `twoLevel_rayleigh_schrodinger_expansion`,
    `twoLevel_secondOrder_nonpos` and `twoLevel_smallCoupling_bound`.
  * `Theory.lean` (this file) imports the modules as the entry point.

  理论卡 TH-000051 —— 非简并微扰论（NDPT），根模块。

  理论卡给出非简并未微扰能级 `E_n⁰`（本征函数 `ψ_n⁰` 已归一化）的
  Rayleigh–Schrödinger（RS）展开：一级能量为期望值 `⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`，
  二级能量为求和 `Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|²/(E_n⁰-E_m⁰)`，一级波函数为
  `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`。仅当矩阵元相对
  能级间距很小时展开才有意义。

  工件组织如下。

  * `Definitions.lean` 固定模型与记号：微扰矩阵元
    `matrixElement V b m n = ⟪b m, V (b n)⟫`、能级间距
    `levelGap E n m = E n - E m`、一级能量 `firstOrderEnergy` 及其实部
    `firstOrderShift`、二级能量 `secondOrderEnergy`、一级波函数
    `firstOrderState`、非简并谓词 `NondegenerateAt`，以及包装共享 kernel 接口
    `ChemLean.Kernel.PerturbationInterface` 的 `perturbationInterface`。
  * `Proofs.lean` 证明数学内容：当 `V` 自伴时一级期望值为实数
    （`firstOrderEnergy_im_zero`、`firstOrderEnergy_eq_shift`）；一级态与
    未微扰态正交（`firstOrderState_orthogonal`）；一级态满足一阶方程
    （`firstOrder_equation`）；二级求和等于 `Ĥ′` 在一级态中的期望值
    （`secondOrderEnergy_eq_inner`、`secondOrderEnergy_eq_inner_perturbation`）；
    基态二级移动非正（`secondOrderEnergy_nonpos_ground`）；小耦合界
    （`secondOrderEnergy_abs_le_of_small`）定量化卡片的小量假设。另给出显式
    二能级模型（`twoLevel_secondOrderEnergy = -1`、
    `twoLevel_firstOrderState = -ψ₁⁰`）用于非平凡性检查。
  * `Statements.lean` 陈述卡片级总定理 `rayleigh_schrodinger_expansion`、
    基态与小耦合推论，以及具体二能级实例
    `twoLevel_rayleigh_schrodinger`、`twoLevel_rayleigh_schrodinger_expansion`、
    `twoLevel_secondOrder_nonpos`、`twoLevel_smallCoupling_bound`。
  * `Theory.lean`（本文件）作为入口 import 上述模块。
-/
import Statements
