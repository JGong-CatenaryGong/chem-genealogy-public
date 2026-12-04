import Proofs

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Statements module / 命题模块.

  【中文】本模块给出理论卡陈述的打包命题 `HFSCF.HFSelfConsistentFieldStatement`、主定理
  `HFSCF.hf_scf_main` 及其在二维具体模型上的实例化 `HFSCF.exampleModel_hf_scf_main`。

  主定理的假设全部显式出现：
  * `VariationalFockBridge M`——「HF 行列式的变分最优性蕴含 Fock 方程」这一桥前提（理论卡陈述了该结论
    但未证明，记入 `report.json.premise_gaps`）；
  * `M.IsHFOptimal`——HF 对单一 Slater 行列式作变分优化；
  * `M.SCFOrbit seq`——SCF 宏迭代确实按「由当前轨道构造 Fock 算符、再解本征方程」进行。
  结论包含：占据自旋轨道满足 Fock 方程 $\hat{f}\chi_i=\varepsilon_i\chi_i$（其中
  $\hat{f}=\hat{h}+\sum_{j\in occ}(\hat{J}_j-\hat{K}_j)$ 由其自身解构造）、迭代到达不动点即为自洽解、
  HF 能量是精确能量的上界、相关能非正且恰为两者之差。

  [English] This module gives the packaged statement `HFSCF.HFSelfConsistentFieldStatement`, the main theorem
  `HFSCF.hf_scf_main` and its instantiation on the concrete two-dimensional model
  `HFSCF.exampleModel_hf_scf_main`.

  Every hypothesis of the main theorem appears explicitly:
  * `VariationalFockBridge M` — the bridge premise that variational optimality of the HF determinant implies
    the Fock equations (the card states this conclusion but does not prove it; it is recorded in
    `report.json.premise_gaps`);
  * `M.IsHFOptimal` — HF variationally optimizes a single Slater determinant;
  * `M.SCFOrbit seq` — the SCF macro-iteration really proceeds by building the Fock operator from the current
    orbitals and then solving the eigen-equations.
  The conclusion contains: the occupied spin-orbitals satisfy the Fock equations
  $\hat{f}\chi_i=\varepsilon_i\chi_i$ with $\hat{f}=\hat{h}+\sum_{j\in occ}(\hat{J}_j-\hat{K}_j)$ built
  from its own solutions, reaching a fixed point of the iteration yields a self-consistent solution, the HF
  energy upper-bounds the exact energy, and the correlation energy is nonpositive and is exactly their
  difference.
-/

namespace HFSCF

/-- 【中文】理论卡陈述的打包命题：Fock 方程、自洽性、SCF 迭代至自洽、HF 能量上界与相关能。

[English] The packaged statement of the theory card: the Fock equations, self-consistency, iteration to
self-consistency, the HF energy upper bound and the correlation energy. -/
def HFSelfConsistentFieldStatement {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    {State : Type*} (M : HFModel χ ι) (V : HFRayleigh State) (seq : ℕ → (ι → χ)) : Prop :=
  M.IsFockSolution ∧
  M.IsSelfConsistent M.orbital ∧
  (∀ n : ℕ, HFModel.IsStationaryAt seq n → M.IsSelfConsistent (seq n)) ∧
  V.Eexact ≤ V.EHF ∧
  V.correlationEnergy ≤ 0 ∧
  V.EHF + V.correlationEnergy = V.Eexact

/-- 【中文】主定理：Hartree–Fock 自洽场理论的理论卡陈述。给定 HF 模型 `M`、变分数据 `V`、桥前提
`B`、HF 行列式的变分最优性 `hopt` 与一条 SCF 迭代轨道 `horbit`，则
* 占据自旋轨道满足 Fock 方程 $\hat{f}\chi_i=\varepsilon_i\chi_i$，Fock 算符
  $\hat{f}=\hat{h}+\sum_{j\in occ}(\hat{J}_j-\hat{K}_j)$ 由这些轨道本身构造（自洽）；
  * SCF 迭代的任一不动点都是自洽解，即「迭代至自洽」；
  * HF 能量是精确非相对论能量的上界 $E_{\mathrm{exact}}\le E_{\mathrm{HF}}$；
  * 相关能 $E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}\le 0$，且
    $E_{\mathrm{HF}}+E_{\mathrm{corr}}=E_{\mathrm{exact}}$。

[English] Main theorem: the theory-card statement of Hartree–Fock self-consistent-field theory. Given the HF
model `M`, the variational data `V`, the bridge premise `B`, the variational optimality `hopt` of the
HF determinant and an SCF iteration orbit `horbit`, then
* the occupied spin-orbitals satisfy the Fock equations $\hat{f}\chi_i=\varepsilon_i\chi_i$, where the Fock
  operator $\hat{f}=\hat{h}+\sum_{j\in occ}(\hat{J}_j-\hat{K}_j)$ is built from those very orbitals
  (self-consistency);
* every fixed point of the SCF iteration is a self-consistent solution, i.e. "solved iteratively to
  self-consistency";
* the HF energy is an upper bound to the exact nonrelativistic energy,
  $E_{\mathrm{exact}}\le E_{\mathrm{HF}}$;
* the correlation energy $E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}\le0$ and
  $E_{\mathrm{HF}}+E_{\mathrm{corr}}=E_{\mathrm{exact}}$. -/
theorem hf_scf_main {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*} {State : Type*}
    (M : HFModel χ ι) (V : HFRayleigh State)
    (B : VariationalFockBridge M) (hopt : M.IsHFOptimal)
    (seq : ℕ → (ι → χ)) (horbit : M.SCFOrbit seq) :
    HFSelfConsistentFieldStatement M V seq := by
  have hsol : M.IsFockSolution := M.fock_equations_of_bridge B hopt
  refine ⟨hsol, M.isFockSolution_iff_selfConsistent.mp hsol, ?_,
    V.hf_energy_ge_exact, V.correlationEnergy_nonpos, V.energy_add_correlationEnergy⟩
  intro n hn
  exact M.selfConsistent_of_stationary horbit hn

/-- 【中文】变分一半的独立陈述：HF 能量上界、相关能非正、能量分解与相关能为零的判据。

[English] The variational half stated independently: the HF energy upper bound, nonpositivity of the
correlation energy, the energy decomposition and the criterion for vanishing correlation energy. -/
theorem hf_energy_bounds {State : Type*} (V : HFRayleigh State) :
    V.Eexact ≤ V.EHF ∧
    V.correlationEnergy ≤ 0 ∧
    V.EHF + V.correlationEnergy = V.Eexact ∧
    (V.correlationEnergy = 0 ↔ V.EHF = V.Eexact) :=
  ⟨V.hf_energy_ge_exact, V.correlationEnergy_nonpos, V.energy_add_correlationEnergy,
    V.correlationEnergy_eq_zero_iff⟩

/-- 【中文】SCF 一半的独立陈述：SCF 迭代的任一不动点都是自洽解。

[English] The SCF half stated independently: every fixed point of the SCF iteration is a self-consistent
solution. -/
theorem scf_iteration_to_self_consistency {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    (M : HFModel χ ι) (seq : ℕ → (ι → χ)) (horbit : M.SCFOrbit seq) :
    ∀ n : ℕ, HFModel.IsStationaryAt seq n → M.IsSelfConsistent (seq n) :=
  fun _ hn => M.selfConsistent_of_stationary horbit hn

/-- 【中文】非平凡性实例化：把主定理应用于二维具体模型 `exampleModel` 与严格上界变分实例
`exampleRayleighStrict`，常值 SCF 迭代轨道由已证明的自洽性给出。该实例中 Fock 方程非平凡成立
（$\varepsilon=3$），HF 上界严格（$0<1$），相关能严格为负（$-1$）。

[English] Nontriviality instantiation: apply the main theorem to the concrete two-dimensional model
`exampleModel` and the strict-bound variational instance `exampleRayleighStrict`, with the constant SCF
orbit supplied by the proved self-consistency. In this instance the Fock equations hold nontrivially
($\varepsilon=3$), the HF bound is strict ($0<1$) and the correlation energy is strictly negative ($-1$). -/
theorem exampleModel_hf_scf_main :
    HFSelfConsistentFieldStatement exampleModel exampleRayleighStrict
      (fun _ : ℕ => exampleModel.orbital) :=
  hf_scf_main exampleModel exampleRayleighStrict exampleBridge exampleModel_isHFOptimal
    (fun _ : ℕ => exampleModel.orbital) (fun _ => exampleModel_selfConsistent)

end HFSCF
