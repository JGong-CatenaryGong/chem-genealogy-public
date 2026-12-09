/-
  Relation interface — LEFT theory TH-000053 (Hartree–Fock Self-Consistent-Field Theory, version 3).

  【中文】本文件是左方理论 TH-000053 已接受提交 `sub_6f891ed09b8aae5e30594e3b`
  （仓库提交 `32a08ca4634f86b69861e4fdced26597f68cbb16`）中 `Definitions.lean` 的**逐字副本**，
  仅用于在本关系工件中引用左方接口声明；声明名、签名与文档均保持原样，未作任何修改。
  左方后续模块（`Proofs/Derivation.lean`、`Proofs/Properties.lean`、`Proofs/Checks.lean`、
  `Statements.lean`）不在本副本中，本工件只使用 `Definitions.lean` 中声明的对象。

  [English] Verbatim copy of `Definitions.lean` from the accepted left submission
  `sub_6f891ed09b8aae5e30594e3b` (repo commit `32a08ca4634f86b69861e4fdced26597f68cbb16`) of theory
  TH-000053. Declaration names, signatures and docstrings are unchanged; this copy only serves to
  reference the left interface from the relation artifact. The remaining left modules are not copied.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Spectral
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  (Hartree–Fock 自洽场理论)
  Definitions module / 定义模块.

  Theory Card (statement_zh): Hartree–Fock方法对单一Slater行列式波函数作变分优化,所得占据自旋轨道满足Fock方程
  $\hat{f}(1)\chi_{i}(1)=\varepsilon_{i}\chi_{i}(1)$,Fock算符$\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$
  包含单电子部分以及由全部占据自旋轨道构成的库仑算符Ĵ_j与交换算符K̂_j。由于算符依赖于其自身解,方程须迭代求解至
  自洽(SCF)。HF能量是精确非相对论能量的上界,其差额定义相关能。

  Theory Card (statement_en): The Hartree–Fock method variationally optimizes a single Slater-determinant
  wavefunction; the resulting occupied spin-orbitals satisfy the Fock equations
  $\hat{f}(1)\chi_{i}(1) = \varepsilon_{i}\chi_{i}(1)$, where the Fock operator
  $\hat{f} = \hat{h} + \sum_{j}(\hat{J}_{j} - \hat{K}_{j})$ contains the one-electron part plus Coulomb
  operators Ĵ_j and exchange operators K̂_j built from all occupied spin-orbitals. Because the operator depends
  on its own solutions, the equations are solved iteratively to self-consistency (SCF). The HF energy is an upper
  bound to the exact nonrelativistic energy; the difference defines the correlation energy.

  【中文】本模块只引入理论卡显式给出的数学对象：
  * `HFSCF.HFModel`：单电子部分 $\hat{h}$、由占据自旋轨道 $\chi_j$ 构造的库仑算符 $\hat{J}_j$ 与交换算符
    $\hat{K}_j$、占据自旋轨道标号集 `occ`、占据自旋轨道 `orbital`，以及单一 Slater 行列式的能量泛函
    `detEnergy`。自旋轨道空间取一般实向量空间 `χ`，算符取 `χ →ₗ[ℝ] χ`。
  * `HFSCF.HFModel.meanField` / `HFSCF.HFModel.fockOn` / `HFSCF.HFModel.fock`：平均场贡献
    $\hat{J}_j-\hat{K}_j$ 与 Fock 算符 $\hat{f}=\hat{h}+\sum_{j\in occ}(\hat{J}_j-\hat{K}_j)$。
  * `HFSCF.HFModel.IsFockSolution` / `HFSCF.HFModel.SCFStep` / `HFSCF.HFModel.IsSelfConsistent` /
    `HFSCF.HFModel.SCFOrbit` / `HFSCF.HFModel.IsStationaryAt`：Fock 方程、一次 SCF 宏迭代、自洽解与
    「迭代至自洽」的形式化。
  * `HFSCF.VariationalFockBridge`：变分最优蕴含 Fock 方程这一桥前提，卡片未给出证明，作为显式结构保留。
  * `HFSCF.HFRayleigh`：变分原理、单一 Slater 行列式类与 HF 行列式；`HFSCF.HFRayleigh.EHF`、
    `HFSCF.HFRayleigh.correlationEnergy` 为 HF 能量与相关能。

  [English] This module introduces only the mathematical objects the theory card states explicitly:
  * `HFSCF.HFModel`: the one-electron part $\hat{h}$, the Coulomb operators $\hat{J}_j$ and exchange
    operators $\hat{K}_j$ built from the occupied spin-orbital $\chi_j$, the set `occ` of occupied
    spin-orbital labels, the occupied spin-orbitals `orbital`, and the energy functional `detEnergy` of a
    single Slater determinant. The spin-orbital space is a general real vector space `χ` and operators are
    `χ →ₗ[ℝ] χ`.
  * `HFSCF.HFModel.meanField` / `HFSCF.HFModel.fockOn` / `HFSCF.HFModel.fock`: the mean-field
    contribution $\hat{J}_j-\hat{K}_j$ and the Fock operator
    $\hat{f}=\hat{h}+\sum_{j\in occ}(\hat{J}_j-\hat{K}_j)$.
  * `HFSCF.HFModel.IsFockSolution` / `HFSCF.HFModel.SCFStep` / `HFSCF.HFModel.IsSelfConsistent` /
    `HFSCF.HFModel.SCFOrbit` / `HFSCF.HFModel.IsStationaryAt`: the Fock equations, one SCF macro-iteration,
    self-consistent solutions and the formalization of "solved iteratively to self-consistency".
  * `HFSCF.VariationalFockBridge`: the bridge premise that variational optimality implies the Fock equations;
    the card does not prove it, so it is kept as an explicit structure.
  * `HFSCF.HFRayleigh`: the variational principle, the single-Slater-determinant class and the HF determinant;
    `HFSCF.HFRayleigh.EHF` and `HFSCF.HFRayleigh.correlationEnergy` are the HF energy and the correlation
    energy.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0. The only imports outside the package are
  the kernel modules `ChemLean.Kernel.Units` and `ChemLean.Kernel.Spectral` plus the minimal Mathlib modules
  listed above; the umbrella `Mathlib` module is deliberately avoided.
-/

namespace HFSCF

open ChemLean.Kernel

/-- Shared convention record for the Hartree–Fock SCF model. / Hartree–Fock SCF 模型的共享约定记录。 -/
def hfConvention : QuantityConvention := {
  symbol := "f, h, J_j, K_j, χ_i, ε_i, E_HF, E_exact, E_corr"
  unit := "energy in coherent-SI or Hartree; spin-orbitals are elements of an abstract real vector space"
  reference := "nonrelativistic electronic Hamiltonian; no thermodynamic standard state is involved"
}

/-- 【中文】Hartree–Fock 模型：自旋轨道空间 `χ` 上的单电子部分 `h`、由占据自旋轨道构造的库仑算符
`J` 与交换算符 `K`、占据自旋轨道标号集 `occ`、占据自旋轨道 `orbital`，以及单一 Slater 行列式的
能量泛函 `detEnergy`。所有物理内容都作为显式字段出现，没有任何隐含的物理前提。

[English] The Hartree–Fock model: the one-electron part `h` on the spin-orbital space `χ`, the Coulomb
operators `J` and exchange operators `K` built from occupied spin-orbitals, the set `occ` of occupied
spin-orbital labels, the occupied spin-orbitals `orbital`, and the energy functional `detEnergy` of a single
Slater determinant. All physical content appears as explicit fields; no hidden physical premise is introduced. -/
structure HFModel (χ : Type*) [AddCommGroup χ] [Module ℝ χ] (ι : Type*) where
  /-- 单电子部分 $\hat{h}$ / the one-electron part $\hat{h}$ -/
  h : χ →ₗ[ℝ] χ
  /-- 库仑算符 $\hat{J}_j$，由占据自旋轨道 $\chi_j$ 构造 / the Coulomb operator $\hat{J}_j$ built from $\chi_j$ -/
  J : χ → (χ →ₗ[ℝ] χ)
  /-- 交换算符 $\hat{K}_j$，由占据自旋轨道 $\chi_j$ 构造 / the exchange operator $\hat{K}_j$ built from $\chi_j$ -/
  K : χ → (χ →ₗ[ℝ] χ)
  /-- 占据自旋轨道的标号集 / the set of occupied spin-orbital labels -/
  occ : Finset ι
  /-- 占据自旋轨道 $\chi_i$ / the occupied spin-orbitals $\chi_i$ -/
  orbital : ι → χ
  /-- 单一 Slater 行列式的能量泛函 / the energy functional of a single Slater determinant -/
  detEnergy : (ι → χ) → ℝ
  convention : QuantityConvention := hfConvention

namespace HFModel

variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}

/-- 【中文】平均场贡献 $\hat{J}_j-\hat{K}_j$，即库仑算符与交换算符之差。

[English] The mean-field contribution $\hat{J}_j-\hat{K}_j$, the difference of the Coulomb and exchange
operators. -/
def meanField (M : HFModel χ ι) (φ : χ) : χ →ₗ[ℝ] χ :=
  M.J φ - M.K φ

/-- 【中文】标号集 `s` 上的 Fock 算符 $\hat{h}+\sum_{j\in s}(\hat{J}_j-\hat{K}_j)$。

[English] The Fock operator on the label set `s`, $\hat{h}+\sum_{j\in s}(\hat{J}_j-\hat{K}_j)$. -/
def fockOn (M : HFModel χ ι) (s : Finset ι) (orb : ι → χ) : χ →ₗ[ℝ] χ :=
  M.h + ∑ j ∈ s, M.meanField (orb j)

/-- 【中文】Fock 算符 $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$，求和遍及全部占据自旋轨道。

[English] The Fock operator $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$, summed over all occupied
spin-orbitals. -/
def fock (M : HFModel χ ι) (orb : ι → χ) : χ →ₗ[ℝ] χ :=
  M.fockOn M.occ orb

/-- 【中文】占据自旋轨道满足 Fock 方程 $\hat{f}\chi_i=\varepsilon_i\chi_i$（并要求 $\chi_i\neq0$，
以排除零向量这一平凡解）。

[English] The occupied spin-orbitals satisfy the Fock equations $\hat{f}\chi_i=\varepsilon_i\chi_i$ (with
$\chi_i\neq0$ required so that the zero vector is not a trivial solution). -/
def IsFockSolution (M : HFModel χ ι) : Prop :=
  ∀ i ∈ M.occ, M.orbital i ≠ 0 ∧ ∃ ε : ℝ, M.fock M.orbital (M.orbital i) = ε • M.orbital i

/-- 【中文】一次 SCF 宏迭代：由当前轨道 `orb` 构造 Fock 算符，新轨道 `orb'` 是该算符的本征轨道。

[English] One SCF macro-iteration: the Fock operator is built from the current orbitals `orb` and the new
orbitals `orb'` are eigen-orbitals of that operator. -/
def SCFStep (M : HFModel χ ι) (orb orb' : ι → χ) : Prop :=
  ∀ i ∈ M.occ, orb' i ≠ 0 ∧ ∃ ε : ℝ, M.fock orb (orb' i) = ε • orb' i

/-- 【中文】自洽解：轨道既是构造 Fock 算符的输入，又是该算符的本征轨道（SCF 不动点）。

[English] A self-consistent solution: the orbitals are both the input that builds the Fock operator and the
eigen-orbitals of that operator (an SCF fixed point). -/
def IsSelfConsistent (M : HFModel χ ι) (orb : ι → χ) : Prop :=
  M.SCFStep orb orb

/-- 【中文】SCF 迭代轨道：每一步都由上一步的 Fock 算符产生新的本征轨道。

[English] An SCF iteration orbit: each step produces new eigen-orbitals of the Fock operator built from the
previous step. -/
def SCFOrbit (M : HFModel χ ι) (seq : ℕ → (ι → χ)) : Prop :=
  ∀ n : ℕ, M.SCFStep (seq n) (seq (n + 1))

/-- 【中文】SCF 迭代在第 `n` 步达到不动点（相邻两步的轨道相同）。

[English] The SCF iteration reaches a fixed point at step `n` (two consecutive steps have the same orbitals). -/
def IsStationaryAt (seq : ℕ → (ι → χ)) (n : ℕ) : Prop :=
  seq (n + 1) = seq n

/-- 【中文】HF 行列式在单一 Slater 行列式类中变分最优（能量最小）。

[English] The HF determinant is variationally optimal (energy minimizing) within the class of single Slater
determinants. -/
def IsHFOptimal (M : HFModel χ ι) : Prop :=
  ∀ orb' : ι → χ, M.detEnergy M.orbital ≤ M.detEnergy orb'

end HFModel

/-- 【中文】桥前提：HF 行列式的变分最优性蕴含 Fock 方程。理论卡陈述了这一结论但没有给出证明，本工件
不推导它，而是把它作为显式结构保留；其字段 `optimal_implies_fock` 就是该蕴含。

[English] The bridge premise: variational optimality of the HF determinant implies the Fock equations. The
theory card states this conclusion but does not prove it; this artifact does not derive it and keeps it as an
explicit structure whose field `optimal_implies_fock` is exactly that implication. -/
structure VariationalFockBridge {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    (M : HFModel χ ι) : Prop where
  optimal_implies_fock : M.IsHFOptimal → M.IsFockSolution

/-- 【中文】变分数据：试探态能量泛函、容许态、精确非相对论能量 $E_{\mathrm{exact}}$、变分原理
（精确能量是每个容许态能量的下界）、单一 Slater 行列式类及其容许性，以及变分最优的 HF 行列式。

[English] The variational data: the trial-state energy functional, admissible states, the exact nonrelativistic
energy $E_{\mathrm{exact}}$, the variational principle (the exact energy is a lower bound of the energy of every
admissible state), the class of single Slater determinants together with its admissibility, and the
variationally optimal HF determinant. -/
structure HFRayleigh (State : Type*) where
  /-- 试探态的能量期望值 / the energy expectation value of a trial state -/
  energy : State → ℝ
  /-- 容许态（归一化、边界条件、Pauli 反对称性）/ admissible states (normalization, boundary conditions, Pauli antisymmetry) -/
  admissible : State → Prop
  /-- 精确非相对论基态能量 / the exact nonrelativistic ground-state energy -/
  Eexact : ℝ
  /-- 变分原理：精确能量是每个容许态能量的下界 / the variational principle: the exact energy lower-bounds every admissible state -/
  exact_le : ∀ s : State, admissible s → Eexact ≤ energy s
  /-- 单一 Slater 行列式态 / single Slater determinant states -/
  IsDeterminant : State → Prop
  /-- 每个单一 Slater 行列式都是容许试探态 / every single Slater determinant is an admissible trial state -/
  det_admissible : ∀ s : State, IsDeterminant s → admissible s
  /-- HF 行列式 / the HF determinant -/
  hf : State
  /-- HF 行列式属于单一 Slater 行列式类 / the HF determinant belongs to the determinant class -/
  hf_isDet : IsDeterminant hf
  /-- HF 对行列式作变分优化：其能量是行列式类中的最小值 / HF optimizes over determinants: its energy is minimal in the determinant class -/
  hf_optimal : ∀ s : State, IsDeterminant s → energy hf ≤ energy s
  convention : QuantityConvention := hfConvention

namespace HFRayleigh

variable {State : Type*}

/-- 【中文】HF 能量 $E_{\mathrm{HF}}$，即 HF 行列式的能量期望值。

[English] The HF energy $E_{\mathrm{HF}}$, the energy expectation value of the HF determinant. -/
def EHF (V : HFRayleigh State) : ℝ := V.energy V.hf

/-- 【中文】电子相关能 $E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}$，即精确能量与 HF 能量之差。

[English] The electron correlation energy $E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}$, the difference
between the exact and the HF energy. -/
def correlationEnergy (V : HFRayleigh State) : ℝ := V.Eexact - V.EHF

end HFRayleigh

end HFSCF
