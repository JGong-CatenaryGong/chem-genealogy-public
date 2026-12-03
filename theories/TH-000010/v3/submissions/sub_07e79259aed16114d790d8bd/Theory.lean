import Statements

/-!
  Theory TH-000010 — Restricted Access to Conical Intersection Mechanism（锥形交叉受限可达机制）
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): For a solution state and an aggregate state described by the same positive
  radiative rate k_r, nonradiative prefactor A_nr, temperature T, and Boltzmann constant k_B, let the
  nonradiative rate be k_nr = A_nr exp(-B_access/(k_B T)) and the quantum yield be Φ = k_r/(k_r+k_nr), where
  B_access is the access barrier. If the aggregate has a strictly larger access barrier and no other changed
  parameters, then its k_nr is strictly smaller and its Φ is strictly larger than in solution. The statement is
  conditional on the restricted-access mechanism and on holding the listed parameters fixed; it is not a general
  theorem about every aggregated photochemical system.

  理论卡（statement_zh）：设溶液相和聚集相共享正辐射速率 k_r、非辐射前因子 A_nr、温度 T 和 Boltzmann 常数
  k_B，非辐射速率写成 k_nr=A_nr exp(−B_access/(k_BT))，量子产额为 Φ=k_r/(k_r+k_nr)，其中 B_access 为可达势垒。
  若聚集相的可达势垒严格更大，且其他列出的参数固定不变，则其 k_nr 严格更小、Φ 严格更大。该结论以受限可达机制
  和参数固定为前提，并不是关于所有聚集光化学体系的普遍定理。

  Module layout / 模块布局：
  * `Definitions` — `RACI.nonradiativeRate`、`RACI.quantumYield`、共享参数组 `RACI.SharedParams`（含
    实例化函数与解包定理）以及与 kernel 对齐用的 `RACI.accessEnsemble`。
  * `Proofs.Derivation` — 非辐射速率的正性、势垒严格增大则速率严格下降、双向判据。
  * `Proofs.Properties` — 量子产额的正性、上界 $1$、关于 $k_{nr}$ 的严格递减性、双向判据与双通道分解恒等式。
  * `Proofs.Checks` — 单位归一化 kernel 常数实例、具体数值检查、三条正性假设的必要性检查。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 主定理 `RACI.raci_mechanism`、双向判据、kernel 实例化、非空见证与 kernel 桥恒等式。

  Scope notes / 范围说明：主定理只使用卡片列出的参数与“聚集相势垒严格更大”这一输入假设。卡片未显式声明但
  证明需要的正性前提（$A_{nr}>0$、$T>0$）作为显式定理假设保留，并记入 `report.json.premise_gaps`；$k_B>0$
  由 kernel `PhysicalConstants.kB_pos` 给出。势垒升高本身是输入假设，本工件不声称聚集必然提高势垒，也不声称
  该结论适用于所有聚集光化学体系。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task payload. The
  only imports outside the package are `ChemLean.Kernel.Units` and `ChemLean.Kernel.StatMech`; the artifact
  does not import the umbrella `Mathlib` module.
-/
