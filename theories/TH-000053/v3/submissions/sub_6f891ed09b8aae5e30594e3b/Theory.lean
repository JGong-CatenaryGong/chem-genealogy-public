import Statements

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  (Hartree–Fock 自洽场理论)
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): The Hartree–Fock method variationally optimizes a single Slater-determinant
  wavefunction; the resulting occupied spin-orbitals satisfy the Fock equations
  $\hat{f}(1)\chi_{i}(1) = \varepsilon_{i}\chi_{i}(1)$, where the Fock operator
  $\hat{f} = \hat{h} + \sum_{j}(\hat{J}_{j} - \hat{K}_{j})$ contains the one-electron part plus Coulomb
  operators Ĵ_j and exchange operators K̂_j built from all occupied spin-orbitals. Because the operator depends
  on its own solutions, the equations are solved iteratively to self-consistency (SCF). The HF energy is an upper
  bound to the exact nonrelativistic energy; the difference defines the correlation energy.

  理论卡（statement_zh）：Hartree–Fock方法对单一Slater行列式波函数作变分优化,所得占据自旋轨道满足Fock方程
  $\hat{f}(1)\chi_{i}(1)=\varepsilon_{i}\chi_{i}(1)$,Fock算符
  $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$包含单电子部分以及由全部占据自旋轨道构成的库仑算符
  Ĵ_j与交换算符K̂_j。由于算符依赖于其自身解,方程须迭代求解至自洽(SCF)。HF能量是精确非相对论能量的上界,
  其差额定义相关能。

  Module layout / 模块布局：
  * `Definitions` — `HFSCF.HFModel`（单电子部分 `h`、库仑算符 `J`、交换算符 `K`、占据集 `occ`、
    占据自旋轨道 `orbital`、行列式能量 `detEnergy`）、`HFSCF.HFModel.meanField` /
    `HFSCF.HFModel.fockOn` / `HFSCF.HFModel.fock`、`HFSCF.HFModel.IsFockSolution` /
    `HFSCF.HFModel.SCFStep` / `HFSCF.HFModel.IsSelfConsistent` / `HFSCF.HFModel.SCFOrbit` /
    `HFSCF.HFModel.IsStationaryAt`、桥前提 `HFSCF.VariationalFockBridge`、变分数据
    `HFSCF.HFRayleigh` 及其 `HFSCF.HFRayleigh.EHF` / `HFSCF.HFRayleigh.correlationEnergy`。
  * `Proofs.Derivation` — Fock 算符的作用公式、空占据集退化、单轨道加入、只依赖占据轨道、差值恒等式与
    容斥恒等式。
  * `Proofs.Properties` — 本征轨道代数、SCF 迭代只依赖占据轨道、迭代至自洽、自洽解的一致性、桥前提解包。
  * `Proofs.Variational` — HF 能量上界、相关能非正、能量分解、等号情形与 kernel
    `VariationalInterface` 实例化。
  * `Proofs.Checks` — 二维具体模型与两个变分实例的非空性/非平凡性检验。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 打包命题 `HFSCF.HFSelfConsistentFieldStatement`、主定理 `HFSCF.hf_scf_main`、
    变分与 SCF 两半的独立陈述，以及主定理在具体模型上的实例化。

  Scope notes / 范围说明：主定理 `HFSCF.hf_scf_main` 只使用理论卡列出的对象。理论卡陈述但未证明的三类前提
  作为显式假设保留，并记入 `report.json.premise_gaps`：
  (1) 变分原理（精确能量是每个容许试探态能量的下界）——`HFRayleigh.exact_le`；
  (2) 单一 Slater 行列式是容许试探态——`HFRayleigh.det_admissible`；
  (3) 变分最优蕴含 Fock 方程——`HFSCF.VariationalFockBridge`。
  本工件不声称 Fock 方程可由变分原理推出，也不声称 SCF 迭代必然收敛；`Proofs.Checks` 中的数值实例只用于
  检验形式化的非空性，不是物理上的真实 HF 能量。卡片描述中的「其余所有轨道」与陈述中的「全部占据自旋轨道」
  在求和范围上略有差别，本工件按陈述取 $\sum_{j\in occ}$（含 $j=i$ 自身）。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task payload. The
  only imports outside the package are the kernel modules `ChemLean.Kernel.Units` and
  `ChemLean.Kernel.Spectral` plus the minimal Mathlib modules `Mathlib.Algebra.Module.LinearMap.Basic`,
  `Mathlib.Algebra.Module.Prod`, `Mathlib.Algebra.BigOperators.Group.Finset.Basic`,
  `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith` and `Mathlib.Tactic.Abel`; the artifact does not import
  the umbrella `Mathlib` module.
-/
