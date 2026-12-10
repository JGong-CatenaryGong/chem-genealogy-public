/-
  ChemLean relation package — RIGHT endpoint interface copy.

  theory_no:  TH-000053 (version 3, Hartree–Fock self-consistent-field theory)
  submission: sub_6f891ed09b8aae5e30594e3b   repo_commit: 32a08ca4

  Verbatim copy of the accepted TH-000053 declarations used by this relation
  package (`Definitions` followed by the variational module).  Declaration names,
  namespaces and signatures are unchanged; no relation-side declaration appears
  in this file.
-/

import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HFSCF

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

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Variational module / 变分模块.

  【中文】本模块证明理论卡关于 HF 能量与相关能的两条陈述：
  * 「HF 能量是精确非相对论能量的上界」——`hf_energy_ge_exact`、`hf_upper_bound_chain`、
    `hf_optimal_tightest`；证明使用结构字段 `exact_le`（变分原理）、`det_admissible`（单一 Slater
    行列式是容许试探态）与 `hf_optimal`（HF 对行列式作变分优化）；
  * 「其差额定义相关能」——`correlationEnergy_nonpos`、`energy_add_correlationEnergy`、
    `correlationEnergy_eq_zero_iff`，以及等号情形 `hf_exact_of_determinant_ground`。
  另给出与 kernel `VariationalInterface` 对齐的实例化 `toVariationalInterface`。

  [English] This module proves the two card statements about the HF energy and the correlation energy:
  * "The HF energy is an upper bound to the exact nonrelativistic energy" — `hf_energy_ge_exact`,
    `hf_upper_bound_chain`, `hf_optimal_tightest`; the proofs use the structure fields `exact_le`
    (variational principle), `det_admissible` (a single Slater determinant is an admissible trial state) and
    `hf_optimal` (HF optimizes over determinants);
  * "the difference defines the correlation energy" — `correlationEnergy_nonpos`,
    `energy_add_correlationEnergy`, `correlationEnergy_eq_zero_iff`, and the equality case
    `hf_exact_of_determinant_ground`.
  It also provides the instantiation `toVariationalInterface` aligned with the kernel
  `VariationalInterface`.
-/

open ChemLean.Kernel

namespace HFRayleigh

variable {State : Type*}

/-! ### HF 能量是精确能量的上界 / The HF energy upper-bounds the exact energy -/

/-- 【中文】HF 能量是精确非相对论能量的上界：$E_{\mathrm{exact}}\le E_{\mathrm{HF}}$。证明：HF 行列式是
单一 Slater 行列式，因而是容许试探态，再由变分原理即得。

[English] The HF energy is an upper bound to the exact nonrelativistic energy:
$E_{\mathrm{exact}}\le E_{\mathrm{HF}}$. Proof: the HF determinant is a single Slater determinant, hence an
admissible trial state, and the variational principle applies. -/
theorem hf_energy_ge_exact (V : HFRayleigh State) : V.Eexact ≤ V.EHF :=
  V.exact_le V.hf (V.det_admissible V.hf V.hf_isDet)

/-- 【中文】HF 对行列式作变分优化：任一单一 Slater 行列式的能量都不低于 HF 能量。

[English] HF optimizes over determinants: no single Slater determinant has energy below the HF energy. -/
theorem hf_energy_le_det (V : HFRayleigh State) {s : State} (hs : V.IsDeterminant s) :
    V.EHF ≤ V.energy s :=
  V.hf_optimal s hs

/-- 【中文】上界链：$E_{\mathrm{exact}}\le E_{\mathrm{HF}}\le E(\text{任一 Slater 行列式})$。

[English] The bound chain: $E_{\mathrm{exact}}\le E_{\mathrm{HF}}\le E(\text{any Slater determinant})$. -/
theorem hf_upper_bound_chain (V : HFRayleigh State) {s : State} (hs : V.IsDeterminant s) :
    V.Eexact ≤ V.EHF ∧ V.EHF ≤ V.energy s :=
  ⟨V.hf_energy_ge_exact, V.hf_energy_le_det hs⟩

/-- 【中文】HF 给出行列式类中最好的上界：对任一单一 Slater 行列式，HF 能量是精确能量与该行列式能量之间
最紧的上界。

[English] HF gives the best upper bound inside the determinant class: for any single Slater determinant, the HF
energy is the tightest upper bound between the exact energy and that determinant's energy. -/
theorem hf_optimal_tightest (V : HFRayleigh State) {s : State} (hs : V.IsDeterminant s) :
    V.Eexact ≤ V.EHF ∧ V.EHF ≤ V.energy s ∧ V.Eexact ≤ V.energy s :=
  ⟨V.hf_energy_ge_exact, V.hf_energy_le_det hs,
    le_trans V.hf_energy_ge_exact (V.hf_energy_le_det hs)⟩

/-! ### 相关能 / The correlation energy -/

/-- 【中文】相关能非正：$E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}\le 0$，即相关能是
HF 能量相对精确能量的缺失部分。

[English] The correlation energy is nonpositive: $E_{\mathrm{corr}}=E_{\mathrm{exact}}-E_{\mathrm{HF}}\le0$,
i.e. it is the part missing from the HF energy relative to the exact energy. -/
theorem correlationEnergy_nonpos (V : HFRayleigh State) : V.correlationEnergy ≤ 0 := by
  unfold correlationEnergy
  have h : V.Eexact ≤ V.EHF := V.hf_energy_ge_exact
  linarith

/-- 【中文】能量分解：$E_{\mathrm{HF}}+E_{\mathrm{corr}}=E_{\mathrm{exact}}$，即相关能正是精确能量与
HF 能量之差。

[English] Energy decomposition: $E_{\mathrm{HF}}+E_{\mathrm{corr}}=E_{\mathrm{exact}}$, i.e. the
correlation energy is exactly the difference between the exact and the HF energy. -/
theorem energy_add_correlationEnergy (V : HFRayleigh State) :
    V.EHF + V.correlationEnergy = V.Eexact := by
  unfold correlationEnergy
  ring

/-- 【中文】相关能为零当且仅当 HF 能量等于精确能量。

[English] The correlation energy vanishes if and only if the HF energy equals the exact energy. -/
theorem correlationEnergy_eq_zero_iff (V : HFRayleigh State) :
    V.correlationEnergy = 0 ↔ V.EHF = V.Eexact := by
  unfold correlationEnergy
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- 【中文】等号情形：若精确基态本身可由单一 Slater 行列式表示，则 HF 能量等于精确能量、相关能为零。

[English] Equality case: if the exact ground state is itself representable by a single Slater determinant,
then the HF energy equals the exact energy and the correlation energy vanishes. -/
theorem hf_exact_of_determinant_ground (V : HFRayleigh State)
    (h : ∃ s : State, V.IsDeterminant s ∧ V.energy s = V.Eexact) :
    V.EHF = V.Eexact ∧ V.correlationEnergy = 0 := by
  obtain ⟨s, hs, hE⟩ := h
  have hle : V.EHF ≤ V.Eexact := by
    have h1 : V.EHF ≤ V.energy s := V.hf_energy_le_det hs
    linarith
  have hge : V.Eexact ≤ V.EHF := V.hf_energy_ge_exact
  have heq : V.EHF = V.Eexact := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  unfold correlationEnergy
  linarith

/-! ### 与 kernel `VariationalInterface` 的对齐 / Alignment with the kernel `VariationalInterface` -/

/-- 【中文】把 `HFRayleigh` 实例化为 kernel 的 `VariationalInterface`。理论卡只给出能量上界而没有给出
谱，因此能级阶梯取常值 $E_{\mathrm{exact}}$（`ground_le` 由自反性给出）；试探态能量泛函与容许性分别
取 `energy` 与 `admissible`。

[English] Instantiate `HFRayleigh` as the kernel `VariationalInterface`. The card states only an energy
bound and no spectrum, so the energy ladder is the constant $E_{\mathrm{exact}}$ (`ground_le` is
reflexivity); the trial-state energy functional and admissibility are `energy` and `admissible`. -/
def toVariationalInterface (V : HFRayleigh State) : VariationalInterface State where
  energy := fun _ : ℕ => V.Eexact
  ground_le := fun _ => le_rfl
  energyExpectation := V.energy
  wellBehaved := V.admissible
  normalized := V.admissible
  convention := V.convention

/-- 【中文】kernel 实例的试探态能量泛函就是 `HFRayleigh.energy`。

[English] The trial-state energy functional of the kernel instance is `HFRayleigh.energy`. -/
theorem toVariationalInterface_energyExpectation (V : HFRayleigh State) (s : State) :
    (V.toVariationalInterface).energyExpectation s = V.energy s := rfl

/-- 【中文】kernel 实例的能级阶梯满足 kernel 的基态下界性质。

[English] The energy ladder of the kernel instance satisfies the kernel ground-level lower bound. -/
theorem toVariationalInterface_ground_le (V : HFRayleigh State) (n : ℕ) :
    (V.toVariationalInterface).energy 0 ≤ (V.toVariationalInterface).energy n :=
  SpectralModel.ground_le_apply (V.toVariationalInterface).toSpectralModel n

/-- 【中文】kernel 实例在 HF 行列式上的能量期望值就是 $E_{\mathrm{HF}}$。

[English] The energy expectation value of the kernel instance on the HF determinant is $E_{\mathrm{HF}}$. -/
theorem toVariationalInterface_hf (V : HFRayleigh State) :
    (V.toVariationalInterface).energyExpectation V.hf = V.EHF := rfl

end HFRayleigh

end HFSCF
