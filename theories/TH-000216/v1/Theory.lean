/-
  Theory TH-000216 — SCI（选择性 CI 的二阶行列式选择准则 /
  Selected-CI Second-Order Determinant Selection Criterion）

  Theory.lean — 形式化工件的根模块 / root module of the formalization artifact

  【中文】选择性 CI 用二阶能量贡献决定哪些外部行列式进入变分空间。设参考行列式
  空间 $\mathcal P$ 的 Hamiltonian 本征态为 $|P\rangle$、能量为 $E_P$，外部行列式
  $|D_I\rangle$ 的对角元为 $H_{II}$。Epstein–Nesbet 分解下的二阶贡献为
  $$\Delta E_I^{(2)}=\sum_{P\in\mathcal P}
      \frac{|\langle D_I|\hat H|P\rangle|^2}{E_P-H_{II}},$$
  前提是所有分母非零且参考空间 Hamiltonian 已对角化。选择准则接受
  $|\Delta E_I^{(2)}|$ 超过阈值 $\theta$ 的行列式，并在扩大空间中重新对角化。
  得到变分参考波函数 $\Psi_0$（能量 $E_0$）后，同一公式给出外部二阶估计
  $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$（只计入与参考空间
  连通的行列式）。

  本工件严格区分两类结论：
  * **变分上界**：所选子空间的变分能量始终不低于全 CI 基态能量
    （`variational_selected_subspace_ge_ground`）；
  * **微扰估计**：$E_{\mathrm{PT2}}$ 只是估计，不是严格误差界；它省略高阶项和
    外部行列式之间的耦合（`ePT2_not_a_bound`、`ePT2_omits_external_coupling`）。
  此外，主定理 `rejected_residual_abs_sum_le` 给出被阈值拒绝的剩余二阶尾项的
  定量界：其绝对值不超过 $\theta$ 乘以被拒绝行列式的个数。

  模块布局：
  * `Definitions` — `EpsteinNesbetModel`、`deltaE2`、`connected`、`accepts`、
    `selectedConnDet` / `rejectedConnDet`、`ePT2`、`ePT2Total`、`FullCIModel`、
    `quadForm`、`dot`、`referenceSubspace`、`selectedSubspace`、`IsGroundEnergy`，
    以及具体模型 `modelSingle` / `modelA` / `modelB`；
  * `Proofs.Core` — 选择准则代数、二阶尾项界 `rejected_residual_abs_sum_le`、
    `ePT2_split`；
  * `Proofs.Variational` — Rayleigh 商变分上界、扩大空间单调性、有限维基态本征值；
  * `Proofs.Examples` — 三个具体矩阵模型的精确基态能量（SOS 证书）与两个反例；
  * `Proofs` — 证明模块汇总；
  * `Statements` — 面向关系分析的公开定理层。

  【English】Selected CI uses second-order energy contributions to decide which
  external determinants enter the variational space. Let the reference determinant
  space $\mathcal P$ have Hamiltonian eigenstates $|P\rangle$ with energies $E_P$,
  and let the external determinant $|D_I\rangle$ have diagonal element $H_{II}$.
  Under the Epstein–Nesbet decomposition the second-order contribution is
  $$\Delta E_I^{(2)}=\sum_{P\in\mathcal P}
      \frac{|\langle D_I|\hat H|P\rangle|^2}{E_P-H_{II}},$$
  provided every denominator is nonzero and the reference-space Hamiltonian is
  diagonalized. The selection rule accepts determinants whose
  $|\Delta E_I^{(2)}|$ exceeds a threshold $\theta$, and the Hamiltonian is
  re-diagonalized in the enlarged space. After obtaining a variational reference
  wavefunction $\Psi_0$ with energy $E_0$, the same formula gives the external
  second-order estimate
  $E_{\mathrm{PT2}}=\sum_{I\notin\mathcal P}\Delta E_I^{(2)}$ (only determinants
  connected to the reference space are included).

  This artifact separates two kinds of conclusions:
  * **variational upper bound**: the variational energy of the selected subspace is
    always at least the full-CI ground-state energy
    (`variational_selected_subspace_ge_ground`);
  * **perturbative estimate**: $E_{\mathrm{PT2}}$ is only an estimate, not a strict
    error bound; it omits higher-order terms and the couplings among external
    determinants (`ePT2_not_a_bound`, `ePT2_omits_external_coupling`).
  In addition, the main theorem `rejected_residual_abs_sum_le` gives a quantitative
  bound on the residual second-order tail rejected by the threshold: its absolute
  value is at most $\theta$ times the number of rejected determinants.

  Module layout:
  * `Definitions` — `EpsteinNesbetModel`, `deltaE2`, `connected`, `accepts`,
    `selectedConnDet` / `rejectedConnDet`, `ePT2`, `ePT2Total`, `FullCIModel`,
    `quadForm`, `dot`, `referenceSubspace`, `selectedSubspace`, `IsGroundEnergy`,
    and the concrete models `modelSingle` / `modelA` / `modelB`;
  * `Proofs.Core` — selection-rule algebra, the second-order tail bound
    `rejected_residual_abs_sum_le`, and `ePT2_split`;
  * `Proofs.Variational` — Rayleigh-quotient variational upper bound, monotonicity
    under enlargement, and the finite-dimensional ground-state eigenvalue;
  * `Proofs.Examples` — exact ground-state energies of three concrete matrix models
    (SOS certificates) and two counterexamples;
  * `Proofs` — aggregator of the proof modules;
  * `Statements` — public theorem layer for relation analysis.
-/
import Statements
