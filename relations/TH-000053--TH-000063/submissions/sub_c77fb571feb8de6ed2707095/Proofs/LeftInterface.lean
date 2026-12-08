/-
  Source-annotated interface copy — Theory TH-000053 v3
  (Hartree–Fock Self-Consistent-Field Theory / Hartree–Fock自洽场理论);
  namespace `HFSCF`.
  theory_no: TH-000053
  version: 3
  submission_id: sub_6f891ed09b8aae5e30594e3b
  repo_path: theories/TH-000053/v3/submissions/sub_6f891ed09b8aae5e30594e3b
  repo_commit: 32a08ca4634f86b69861e4fdced26597f68cbb16

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Derivation.lean`, `Proofs/Properties.lean`, `Proofs/Variational.lean`, `Proofs/Checks.lean`, `Statements.lean` (declaration names,
  signatures, definition bodies and proof texts preserved).  Only the
  module-level `import` lines were lifted to the top of this file and the
  artifact-local imports `import Definitions`, `import Proofs.Derivation`, `import Proofs.Properties`, `import Proofs.Variational`, `import Proofs`
  were dropped because the source modules form one interface module here.  Each source module's body is
  wrapped in its own `section`, so file-scoped `variable` declarations
  expire exactly where they did in the original module.  No declaration
  is altered.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Spectral
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Prod

section LeftInterfacePart0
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

end LeftInterfacePart0

section LeftInterfacePart1
/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Derivation module / 推导模块.

  【中文】本模块证明 Fock 算符 $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$ 的结构性质：
  作用公式、空占据集退化、单轨道加入、只依赖占据轨道、差值恒等式与容斥恒等式。这些定理把理论卡
  给出的算符形式拆解为可机械检查的代数结论，其中「Fock 算符依赖于其自身解」被形式化为差值恒等式
  `HFSCF.HFModel.fockOn_sub` 与一致性定理 `HFSCF.HFModel.fockOn_congr`。

  [English] This module proves structural properties of the Fock operator
  $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$: the action formula, the empty-occupation
  degeneration, insertion of a single orbital, dependence only on the occupied orbitals, the difference
  identity and the inclusion–exclusion identity. These theorems unpack the operator form given by the theory
  card into mechanically checkable algebraic statements; "the operator depends on its own solutions" is
  formalized as the difference identity `HFSCF.HFModel.fockOn_sub` and the congruence theorem
  `HFSCF.HFModel.fockOn_congr`.
-/

namespace HFSCF

section SumApply

/-- 【中文】线性映射的有限和作用在向量上等于逐项作用之和（局部辅助引理）。

[English] A finite sum of linear maps applied to a vector equals the sum of the termwise applications (local
auxiliary lemma). -/
theorem finset_sum_apply {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    (s : Finset ι) (F : ι → (χ →ₗ[ℝ] χ)) (x : χ) :
    (∑ j ∈ s, F j) x = ∑ j ∈ s, F j x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, LinearMap.add_apply, ih]

end SumApply

namespace HFModel

variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}

/-- 【中文】平均场贡献的作用：$(\hat{J}_j-\hat{K}_j)x=\hat{J}_j x-\hat{K}_j x$。

[English] Action of the mean-field contribution: $(\hat{J}_j-\hat{K}_j)x=\hat{J}_j x-\hat{K}_j x$. -/
theorem meanField_apply (M : HFModel χ ι) (φ x : χ) :
    M.meanField φ x = M.J φ x - M.K φ x := rfl

/-- 【中文】Fock 算符的作用公式：$\hat{f}x=\hat{h}x+\sum_{j\in s}(\hat{J}_j x-\hat{K}_j x)$。

[English] Action formula of the Fock operator: $\hat{f}x=\hat{h}x+\sum_{j\in s}(\hat{J}_j x-\hat{K}_j x)$. -/
theorem fockOn_apply (M : HFModel χ ι) (s : Finset ι) (orb : ι → χ) (x : χ) :
    M.fockOn s orb x = M.h x + ∑ j ∈ s, (M.J (orb j) x - M.K (orb j) x) := by
  unfold fockOn
  rw [LinearMap.add_apply, finset_sum_apply]
  rfl

/-- 【中文】理论卡给出的 Fock 方程算符形式：$\hat{f}x=\hat{h}x+\sum_{j\in occ}(\hat{J}_j x-\hat{K}_j x)$，
求和遍及全部占据自旋轨道。

[English] The Fock-operator form given by the theory card:
$\hat{f}x=\hat{h}x+\sum_{j\in occ}(\hat{J}_j x-\hat{K}_j x)$, summed over all occupied spin-orbitals. -/
theorem fock_apply (M : HFModel χ ι) (orb : ι → χ) (x : χ) :
    M.fock orb x = M.h x + ∑ j ∈ M.occ, (M.J (orb j) x - M.K (orb j) x) :=
  M.fockOn_apply M.occ orb x

/-- 【中文】空占据集时 Fock 算符退化为单电子部分，此时不再依赖任何轨道。

[English] For an empty occupied set the Fock operator degenerates to the one-electron part and no longer
depends on any orbital. -/
theorem fockOn_empty (M : HFModel χ ι) (orb : ι → χ) :
    M.fockOn ∅ orb = M.h := by
  unfold fockOn
  simp

/-- 【中文】单个标号上的 Fock 算符：$\hat{h}+(\hat{J}_j-\hat{K}_j)$。

[English] The Fock operator on a single label: $\hat{h}+(\hat{J}_j-\hat{K}_j)$. -/
theorem fockOn_singleton (M : HFModel χ ι) (j : ι) (orb : ι → χ) :
    M.fockOn {j} orb = M.h + M.meanField (orb j) := by
  unfold fockOn
  simp

/-- 【中文】加入一个尚未占据的轨道只增加它的平均场贡献 $\hat{J}_j-\hat{K}_j$。

[English] Adding a not-yet-occupied orbital only adds its mean-field contribution $\hat{J}_j-\hat{K}_j$. -/
theorem fockOn_insert [DecidableEq ι] (M : HFModel χ ι) {j : ι} {s : Finset ι} (hj : j ∉ s)
    (orb : ι → χ) :
    M.fockOn (insert j s) orb = M.fockOn s orb + M.meanField (orb j) := by
  unfold fockOn
  rw [Finset.sum_insert hj]
  abel

/-- 【中文】Fock 算符只依赖于占据轨道：若两组轨道在 `s` 上逐点相同，则对应的 Fock 算符相同。
这是「算符依赖于其自身解」的一致性方向。

[English] The Fock operator depends only on the occupied orbitals: if two orbital assignments agree pointwise
on `s`, the corresponding Fock operators coincide. This is the congruence direction of "the operator depends
on its own solutions". -/
theorem fockOn_congr (M : HFModel χ ι) {s : Finset ι} {orb orb' : ι → χ}
    (h : ∀ j ∈ s, orb' j = orb j) :
    M.fockOn s orb' = M.fockOn s orb := by
  unfold fockOn
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [h j hj])

/-- 【中文】Fock 算符的差值恒等式：两组轨道给出的 Fock 算符之差等于各占据轨道平均场贡献之差的和。
这是理论卡「由于算符依赖于其自身解」这一陈述的精确代数形式。

[English] Difference identity for the Fock operator: the difference of the Fock operators built from two
orbital assignments equals the sum of the differences of the mean-field contributions of the occupied orbitals.
This is the precise algebraic form of the card's statement "because the operator depends on its own solutions". -/
theorem fockOn_sub (M : HFModel χ ι) (s : Finset ι) (orb orb' : ι → χ) :
    M.fockOn s orb' - M.fockOn s orb =
      ∑ j ∈ s, (M.meanField (orb' j) - M.meanField (orb j)) := by
  unfold fockOn
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]

/-- 【中文】容斥恒等式：两个占据集之并与交的 Fock 算符之和等于各自 Fock 算符之和。

[English] Inclusion–exclusion identity: the sum of the Fock operators of the union and the intersection of two
occupied sets equals the sum of the individual Fock operators. -/
theorem fockOn_union_inter [DecidableEq ι] (M : HFModel χ ι) (s₁ s₂ : Finset ι) (orb : ι → χ) :
    M.fockOn (s₁ ∪ s₂) orb + M.fockOn (s₁ ∩ s₂) orb =
      M.fockOn s₁ orb + M.fockOn s₂ orb := by
  unfold fockOn
  have hsum : (∑ j ∈ s₁ ∪ s₂, M.meanField (orb j)) + (∑ j ∈ s₁ ∩ s₂, M.meanField (orb j)) =
      (∑ j ∈ s₁, M.meanField (orb j)) + (∑ j ∈ s₂, M.meanField (orb j)) :=
    Finset.sum_union_inter
  calc (M.h + ∑ j ∈ s₁ ∪ s₂, M.meanField (orb j)) + (M.h + ∑ j ∈ s₁ ∩ s₂, M.meanField (orb j))
      = (M.h + M.h) + ((∑ j ∈ s₁ ∪ s₂, M.meanField (orb j)) +
          (∑ j ∈ s₁ ∩ s₂, M.meanField (orb j))) := by abel
    _ = (M.h + M.h) + ((∑ j ∈ s₁, M.meanField (orb j)) +
          (∑ j ∈ s₂, M.meanField (orb j))) := by rw [hsum]
    _ = (M.h + ∑ j ∈ s₁, M.meanField (orb j)) + (M.h + ∑ j ∈ s₂, M.meanField (orb j)) := by abel

/-- 【中文】若两组轨道在 `s` 上给出相同的平均场贡献，则 Fock 算符相同（`fockOn_congr` 的算符层版本）。

[English] If two orbital assignments give the same mean-field contributions on `s`, the Fock operators
coincide (the operator-level version of `fockOn_congr`). -/
theorem fockOn_eq_of_meanField_eq (M : HFModel χ ι) {s : Finset ι} {orb orb' : ι → χ}
    (h : ∀ j ∈ s, M.meanField (orb' j) = M.meanField (orb j)) :
    M.fockOn s orb' = M.fockOn s orb := by
  unfold fockOn
  congr 1
  exact Finset.sum_congr rfl (fun j hj => h j hj)

/-- 【中文】若所有占据轨道的平均场贡献都为零，则 Fock 算符就是单电子部分。

[English] If every occupied orbital has vanishing mean-field contribution, the Fock operator is the
one-electron part. -/
theorem fockOn_eq_h_of_meanField_zero (M : HFModel χ ι) {s : Finset ι} {orb : ι → χ}
    (h : ∀ j ∈ s, M.meanField (orb j) = 0) :
    M.fockOn s orb = M.h := by
  unfold fockOn
  have hsum : (∑ j ∈ s, M.meanField (orb j)) = 0 := by
    rw [Finset.sum_eq_zero]
    intro j hj
    exact h j hj
  rw [hsum, add_zero]

/-- 【中文】`fock` 是 `fockOn` 在占据集 `occ` 上的特例（解包定理）。

[English] `fock` is the specialization of `fockOn` to the occupied set `occ` (unpacking theorem). -/
theorem fock_eq_fockOn_occ (M : HFModel χ ι) (orb : ι → χ) :
    M.fock orb = M.fockOn M.occ orb := rfl

end HFModel

end HFSCF

end LeftInterfacePart1

section LeftInterfacePart2
/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Properties module / 性质模块.

  【中文】本模块证明 Fock 方程与自洽场（SCF）迭代的结构性质：
  * 本征轨道对数乘与加法的代数（`fock_smul_eigen`、`fock_add_eigen_of_eq`、
    `fock_add_not_eigen_of_ne`）；
  * SCF 宏迭代只依赖占据轨道（`scf_step_congr`）、迭代到达不动点即为自洽解
    （`selfConsistent_of_stationary`、`selfConsistent_of_stationary_all`）、自洽解在占据轨道上一致则
    仍自洽（`selfConsistent_congr`）；
  * 变分最优蕴含 Fock 方程这一桥前提的解包定理（`fock_equations_of_bridge`）。

  [English] This module proves structural properties of the Fock equations and of the self-consistent-field
  (SCF) iteration:
  * algebra of eigen-orbitals under scalar multiplication and addition (`fock_smul_eigen`,
    `fock_add_eigen_of_eq`, `fock_add_not_eigen_of_ne`);
  * an SCF macro-iteration depends only on the occupied orbitals (`scf_step_congr`), reaching a fixed point
    of the iteration yields a self-consistent solution (`selfConsistent_of_stationary`,
    `selfConsistent_of_stationary_all`), and a solution agreeing with a self-consistent one on the occupied
    orbitals is again self-consistent (`selfConsistent_congr`);
  * the unpacking theorem for the bridge premise that variational optimality implies the Fock equations
    (`fock_equations_of_bridge`).
-/

namespace HFSCF

namespace HFModel

variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}

/-! ### 本征轨道的代数 / Algebra of eigen-orbitals -/

/-- 【中文】本征方程对数乘封闭：若 $\hat{f}x=\varepsilon x$，则 $\hat{f}(cx)=\varepsilon(cx)$。

[English] The eigen-equation is closed under scalar multiplication: if $\hat{f}x=\varepsilon x$ then
$\hat{f}(cx)=\varepsilon(cx)$. -/
theorem fock_smul_eigen (M : HFModel χ ι) (orb : ι → χ) {x : χ} {ε : ℝ}
    (hx : M.fock orb x = ε • x) (c : ℝ) :
    M.fock orb (c • x) = ε • (c • x) := by
  rw [map_smul, hx, smul_comm]

/-- 【中文】简并本征值下本征轨道之和仍是本征轨道：若 $\hat{f}x=\varepsilon x$ 且
$\hat{f}y=\varepsilon y$，则 $\hat{f}(x+y)=\varepsilon(x+y)$。

[English] For a degenerate eigenvalue the sum of eigen-orbitals is again an eigen-orbital: if
$\hat{f}x=\varepsilon x$ and $\hat{f}y=\varepsilon y$ then $\hat{f}(x+y)=\varepsilon(x+y)$. -/
theorem fock_add_eigen_of_eq (M : HFModel χ ι) (orb : ι → χ) {x y : χ} {ε : ℝ}
    (hx : M.fock orb x = ε • x) (hy : M.fock orb y = ε • y) :
    M.fock orb (x + y) = ε • (x + y) := by
  rw [map_add, hx, hy, smul_add]

/-- 【中文】非简并本征值下本征轨道之和不是本征轨道：若 $\hat{f}x=\varepsilon_1 x$、
$\hat{f}y=\varepsilon_2 y$、$\varepsilon_1\neq\varepsilon_2$，且 $x$ 与 $y$ 线性无关（以
「$a\,x=b\,y$ 只在 $a=b=0$ 时成立」的形式给出），则不存在 $\mu$ 使
$\hat{f}(x+y)=\mu(x+y)$。

[English] For non-degenerate eigenvalues the sum of eigen-orbitals is not an eigen-orbital: if
$\hat{f}x=\varepsilon_1 x$, $\hat{f}y=\varepsilon_2 y$, $\varepsilon_1\neq\varepsilon_2$ and $x,y$ are
linearly independent (given in the form "$a\,x=b\,y$ only when $a=b=0$"), then no $\mu$ satisfies
$\hat{f}(x+y)=\mu(x+y)$. -/
theorem fock_add_not_eigen_of_ne (M : HFModel χ ι) (orb : ι → χ) {x y : χ} {ε₁ ε₂ : ℝ}
    (hx : M.fock orb x = ε₁ • x) (hy : M.fock orb y = ε₂ • y) (hne : ε₁ ≠ ε₂)
    (hind : ∀ a b : ℝ, a • x = b • y → a = 0 ∧ b = 0) :
    ¬ ∃ μ : ℝ, M.fock orb (x + y) = μ • (x + y) := by
  rintro ⟨μ, hμ⟩
  rw [map_add, hx, hy, smul_add] at hμ
  have hsub : (ε₁ - μ) • x = (μ - ε₂) • y := by
    rw [sub_smul, sub_smul]
    calc ε₁ • x - μ • x
        = (ε₁ • x + ε₂ • y) - (μ • x + ε₂ • y) := by abel
      _ = (μ • x + μ • y) - (μ • x + ε₂ • y) := by rw [hμ]
      _ = μ • y - ε₂ • y := by abel
  obtain ⟨h1, h2⟩ := hind (ε₁ - μ) (μ - ε₂) hsub
  exact hne (by linarith)

/-! ### SCF 迭代与自洽解 / SCF iteration and self-consistent solutions -/

/-- 【中文】自洽解的显式刻画：轨道既非零又是自身 Fock 算符的本征轨道。

[English] Explicit characterization of a self-consistent solution: each orbital is nonzero and is an
eigen-orbital of the Fock operator built from the orbitals themselves. -/
theorem isSelfConsistent_iff (M : HFModel χ ι) (orb : ι → χ) :
    M.IsSelfConsistent orb ↔
      ∀ i ∈ M.occ, orb i ≠ 0 ∧ ∃ ε : ℝ, M.fock orb (orb i) = ε • orb i :=
  Iff.rfl

/-- 【中文】`IsFockSolution` 与 `IsSelfConsistent` 在 `M.orbital` 上等价（解包定理）。

[English] `IsFockSolution` and `IsSelfConsistent` coincide on `M.orbital` (unpacking theorem). -/
theorem isFockSolution_iff_selfConsistent (M : HFModel χ ι) :
    M.IsFockSolution ↔ M.IsSelfConsistent M.orbital :=
  Iff.rfl

/-- 【中文】SCF 宏迭代只依赖占据轨道：若 `orb₁` 与 `orb` 在 `occ` 上相同，则由 `orb` 产生的
新轨道同样由 `orb₁` 产生。

[English] An SCF macro-iteration depends only on the occupied orbitals: if `orb₁` agrees with `orb` on
`occ`, the new orbitals produced from `orb` are also produced from `orb₁`. -/
theorem scf_step_congr (M : HFModel χ ι) {orb orb₁ orb' : ι → χ}
    (hstep : M.SCFStep orb orb') (h : ∀ j ∈ M.occ, orb₁ j = orb j) :
    M.SCFStep orb₁ orb' := by
  intro i hi
  obtain ⟨hne, ε, hε⟩ := hstep i hi
  have hfk : M.fock orb₁ = M.fock orb := M.fockOn_congr h
  refine ⟨hne, ε, ?_⟩
  rw [hfk]
  exact hε

/-- 【中文】迭代至自洽：若 SCF 迭代在第 `n` 步达到不动点（相邻两步轨道相同），则第 `n` 步的轨道是
自洽解，其 Fock 算符由其自身解构造。

[English] Iterating to self-consistency: if the SCF iteration reaches a fixed point at step `n` (two
consecutive steps have the same orbitals), then the orbitals at step `n` form a self-consistent solution whose
Fock operator is built from its own solutions. -/
theorem selfConsistent_of_stationary (M : HFModel χ ι) {seq : ℕ → (ι → χ)} {n : ℕ}
    (horbit : M.SCFOrbit seq) (hstat : IsStationaryAt seq n) :
    M.IsSelfConsistent (seq n) := by
  have hstep : M.SCFStep (seq n) (seq (n + 1)) := horbit n
  unfold IsStationaryAt at hstat
  rw [hstat] at hstep
  exact hstep

/-- 【中文】若 SCF 迭代从第 `n` 步起一直保持不动，则第 `n` 步是自洽解。

[English] If the SCF iteration stays stationary from step `n` onwards, then step `n` is a self-consistent
solution. -/
theorem selfConsistent_of_stationary_all (M : HFModel χ ι) {seq : ℕ → (ι → χ)} {n : ℕ}
    (horbit : M.SCFOrbit seq) (hstat : ∀ m : ℕ, n ≤ m → IsStationaryAt seq m) :
    M.IsSelfConsistent (seq n) :=
  M.selfConsistent_of_stationary horbit (hstat n le_rfl)

/-- 【中文】自洽解在占据轨道上一致则仍自洽：Fock 算符只依赖占据轨道，故一致的两组轨道给出同一个算符。

[English] A solution agreeing with a self-consistent one on the occupied orbitals is again self-consistent:
the Fock operator depends only on the occupied orbitals, so agreeing assignments give the same operator. -/
theorem selfConsistent_congr (M : HFModel χ ι) {orb orb' : ι → χ}
    (hsc : M.IsSelfConsistent orb) (h : ∀ j ∈ M.occ, orb' j = orb j) :
    M.IsSelfConsistent orb' := by
  intro i hi
  obtain ⟨hne, ε, hε⟩ := hsc i hi
  have hfk : M.fock orb' = M.fock orb := M.fockOn_congr h
  refine ⟨?_, ε, ?_⟩
  · rw [h i hi]
    exact hne
  · rw [hfk, h i hi]
    exact hε

/-- 【中文】自洽解对应的 Fock 算符在占据轨道一致时相同（`selfConsistent_congr` 的算符层陈述）。

[English] Two assignments agreeing on the occupied orbitals give the same Fock operator (the operator-level
statement behind `selfConsistent_congr`). -/
theorem fock_congr_of_occ_eq (M : HFModel χ ι) {orb orb' : ι → χ}
    (h : ∀ j ∈ M.occ, orb' j = orb j) :
    M.fock orb' = M.fock orb :=
  M.fockOn_congr h

/-- 【中文】常值迭代轨道：自洽解本身给出每一步都不动的 SCF 迭代。

[English] Constant iteration orbit: a self-consistent solution itself gives an SCF iteration that is
stationary at every step. -/
theorem scfOrbit_const_of_selfConsistent (M : HFModel χ ι) {orb : ι → χ}
    (hsc : M.IsSelfConsistent orb) : M.SCFOrbit (fun _ : ℕ => orb) :=
  fun _ => hsc

/-! ### 桥前提的解包 / Unpacking the bridge premise -/

/-- 【中文】桥前提的解包定理：若 HF 行列式变分最优，且接受「变分最优蕴含 Fock 方程」这一桥前提，则占据
自旋轨道满足 Fock 方程。

[English] Unpacking theorem for the bridge premise: if the HF determinant is variationally optimal and the
bridge premise "variational optimality implies the Fock equations" is accepted, then the occupied spin-orbitals
satisfy the Fock equations. -/
theorem fock_equations_of_bridge (M : HFModel χ ι) (B : VariationalFockBridge M)
    (hopt : M.IsHFOptimal) : M.IsFockSolution :=
  B.optimal_implies_fock hopt

end HFModel

end HFSCF

end LeftInterfacePart2

section LeftInterfacePart3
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

namespace HFSCF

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

end LeftInterfacePart3

section LeftInterfacePart4
/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Checks module / 检验模块.

  【中文】本模块提供非空性与非平凡性检验：
  * `exampleModel`：二维实向量空间 $\mathbb{R}\times\mathbb{R}$ 上的具体 HF 模型，单电子部分
    $\hat{h}(x,y)=(x+y,x+y)$，库仑算符 $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$，交换算符为零，
    唯一占据自旋轨道为 $(1,1)$。它满足 Fock 方程（$\varepsilon=3$），但换成 $(1,0)$ 就不满足，
    说明 Fock 方程与自洽条件都不是恒真命题。
  * `exampleModel_fock_ne`：两组不同的占据轨道给出不同的 Fock 算符，说明「算符依赖于其自身解」不是
    空话。
  * `exampleRayleighStrict` / `exampleRayleighTight`：同一能量泛函与同一行列式类下，取
    $E_{\mathrm{exact}}=0$ 得到严格上界（相关能 $-1<0$），取 $E_{\mathrm{exact}}=1$ 得到等号情形
    （相关能为零）。这两个实例说明上界既可以严格也可以取到。
  这里的数值实例只用于检验形式化的非空性，不是物理上的真实 HF 能量。

  [English] This module provides non-vacuity and nontriviality checks:
  * `exampleModel`: a concrete HF model on the two-dimensional real vector space
    $\mathbb{R}\times\mathbb{R}$ with one-electron part $\hat{h}(x,y)=(x+y,x+y)$, Coulomb operator
    $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$, zero exchange operator and the single occupied
    spin-orbital $(1,1)$. It satisfies the Fock equations ($\varepsilon=3$), while $(1,0)$ does not, so
    neither the Fock equations nor the self-consistency condition is a tautology.
  * `exampleModel_fock_ne`: two different sets of occupied orbitals give different Fock operators, so
    "the operator depends on its own solutions" is not vacuous.
  * `exampleRayleighStrict` / `exampleRayleighTight`: with the same energy functional and the same
    determinant class, $E_{\mathrm{exact}}=0$ gives a strict bound (correlation energy $-1<0$) while
    $E_{\mathrm{exact}}=1$ gives the equality case (correlation energy zero). These two instances show that
    the bound can be strict and can also be attained.
  The numerical instances here only check non-vacuity of the formalization; they are not physical HF energies.
-/

namespace HFSCF

/-! ### 二维具体模型 / A concrete two-dimensional model -/

/-- 【中文】单电子部分 $\hat{h}(x,y)=(x+y,x+y)$（非标量算符，故并非每个向量都是本征向量）。

[English] The one-electron part $\hat{h}(x,y)=(x+y,x+y)$ (not a scalar operator, so not every vector is an
eigenvector). -/
def exampleH : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1 + p.2, p.1 + p.2)
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' c p := by
    ext <;> simp <;> ring

/-- 【中文】库仑算符 $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$，依赖构造它的自旋轨道 $\varphi$。

[English] The Coulomb operator $\hat{J}_\varphi=\varphi_1\cdot\mathrm{id}$, which depends on the
spin-orbital $\varphi$ it is built from. -/
def exampleJ : (ℝ × ℝ) → ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
  fun φ => φ.1 • LinearMap.id

/-- 【中文】二维具体 HF 模型：唯一占据自旋轨道为 $(1,1)$，交换算符为零。`detEnergy` 取
$((\text{轨道第一分量})-1)^2$，使 `exampleModel.orbital` 成为行列式类中的极小点，仅用于非空性检验。

[English] The concrete two-dimensional HF model: the single occupied spin-orbital is $(1,1)$ and the exchange
operator is zero. `detEnergy` is $((\text{first component})-1)^2$, which makes
`exampleModel.orbital` minimal in the determinant class; it is used only for non-vacuity checking. -/
def exampleModel : HFModel (ℝ × ℝ) Unit where
  h := exampleH
  J := exampleJ
  K := fun _ => 0
  occ := {()}
  orbital := fun _ => ((1 : ℝ), (1 : ℝ))
  detEnergy := fun orb => ((orb ()).1 - 1) ^ 2

/-- 【中文】具体模型的 Fock 算符作用公式：
$\hat{f}x=(x_1+x_2,\,x_1+x_2)+\varphi_1\,x$，其中 $\varphi$ 是唯一占据自旋轨道。

[English] Action formula of the Fock operator of the concrete model:
$\hat{f}x=(x_1+x_2,\,x_1+x_2)+\varphi_1\,x$, where $\varphi$ is the single occupied spin-orbital. -/
theorem exampleModel_fock_apply (orb : Unit → ℝ × ℝ) (x : ℝ × ℝ) :
    exampleModel.fock orb x = (x.1 + x.2, x.1 + x.2) + (orb ()).1 • x := by
  rw [HFModel.fock_apply]
  simp [exampleModel, exampleH, exampleJ]

/-- 【中文】具体模型的占据自旋轨道满足 Fock 方程，本征值 $\varepsilon=3$。

[English] The occupied spin-orbital of the concrete model satisfies the Fock equations with eigenvalue
$\varepsilon=3$. -/
theorem exampleModel_isFockSolution : exampleModel.IsFockSolution := by
  intro i hi
  have hi' : i ∈ ({()} : Finset Unit) := hi
  rw [Finset.mem_singleton] at hi'
  subst hi'
  refine ⟨?_, (3 : ℝ), ?_⟩
  · simp [exampleModel]
  · rw [exampleModel_fock_apply]
    ext <;> simp [exampleModel] <;> norm_num

/-- 【中文】具体模型在自身占据轨道上自洽。

[English] The concrete model is self-consistent on its own occupied orbitals. -/
theorem exampleModel_selfConsistent : exampleModel.IsSelfConsistent exampleModel.orbital :=
  exampleModel.isFockSolution_iff_selfConsistent.mp exampleModel_isFockSolution

/-- 【中文】非平凡性：把占据轨道换成 $(1,0)$ 就不再自洽——Fock 算符给出 $(2,1)$，它不是 $(1,0)$ 的标量倍。
因此自洽条件不是恒真命题。

[English] Nontriviality: replacing the occupied orbital by $(1,0)$ destroys self-consistency — the Fock
operator gives $(2,1)$, which is not a scalar multiple of $(1,0)$. Hence the self-consistency condition is not
a tautology. -/
theorem exampleModel_not_selfConsistent :
    ¬ exampleModel.IsSelfConsistent (fun _ : Unit => ((1 : ℝ), (0 : ℝ))) := by
  intro h
  have hmem : () ∈ ({()} : Finset Unit) := Finset.mem_singleton_self ()
  obtain ⟨_, ε, hε⟩ := h () hmem
  rw [exampleModel_fock_apply] at hε
  have h2 := congrArg Prod.snd hε
  simp at h2

/-- 【中文】非平凡性：两组不同的占据轨道 $(2,1)$ 与 $(1,1)$ 给出不同的 Fock 算符，说明算符确实依赖于
其自身解。

[English] Nontriviality: the two different occupied orbitals $(2,1)$ and $(1,1)$ give different Fock operators,
so the operator really depends on its own solutions. -/
theorem exampleModel_fock_ne :
    exampleModel.fock (fun _ : Unit => ((2 : ℝ), (1 : ℝ))) ≠
      exampleModel.fock (fun _ : Unit => ((1 : ℝ), (1 : ℝ))) := by
  intro h
  have hx := congrArg (fun (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) => T ((1 : ℝ), (0 : ℝ))) h
  rw [exampleModel_fock_apply, exampleModel_fock_apply] at hx
  have h1 := congrArg Prod.fst hx
  simp at h1

/-- 【中文】具体模型的 HF 行列式在行列式类中变分最优。

[English] The HF determinant of the concrete model is variationally optimal in the determinant class. -/
theorem exampleModel_isHFOptimal : exampleModel.IsHFOptimal := by
  intro orb'
  dsimp [exampleModel]
  have h : ((1 : ℝ) - 1) ^ 2 = 0 := by norm_num
  rw [h]
  exact sq_nonneg ((orb' ()).1 - 1)

/-- 【中文】具体模型的桥前提实例：变分最优蕴含 Fock 方程（此处两侧都已独立证明）。

[English] The bridge-premise instance for the concrete model: variational optimality implies the Fock
equations (both sides are proved independently here). -/
theorem exampleBridge : VariationalFockBridge exampleModel :=
  ⟨fun _ => exampleModel_isFockSolution⟩

/-! ### 变分数据的两个具体实例 / Two concrete instances of the variational data -/

/-- 【中文】玩具能量泛函 $E(s)=(s-3)^2+1$，其最小值为 $1$（在 $s=3$ 处取到）。

[English] The toy energy functional $E(s)=(s-3)^2+1$, whose minimum is $1$ (attained at $s=3$). -/
def exampleEnergy (s : ℝ) : ℝ := (s - 3) ^ 2 + 1

/-- 【中文】严格上界实例：行列式类为 $\{3,5\}$，HF 行列式为 $3$，精确能量取 $E_{\mathrm{exact}}=0$
（真基态不在行列式类中）。于是 $E_{\mathrm{HF}}=1>0$，相关能 $E_{\mathrm{corr}}=-1<0$。

[English] Strict-bound instance: the determinant class is $\{3,5\}$, the HF determinant is $3$, and the exact
energy is $E_{\mathrm{exact}}=0$ (the true ground state is outside the determinant class). Then
$E_{\mathrm{HF}}=1>0$ and $E_{\mathrm{corr}}=-1<0$. -/
def exampleRayleighStrict : HFRayleigh ℝ where
  energy := exampleEnergy
  admissible := fun _ => True
  Eexact := 0
  exact_le := fun s _ => by
    unfold exampleEnergy
    have h : 0 ≤ (s - 3) ^ 2 := sq_nonneg (s - 3)
    linarith
  IsDeterminant := fun s => s = 3 ∨ s = 5
  det_admissible := fun _ _ => trivial
  hf := 3
  hf_isDet := Or.inl rfl
  hf_optimal := fun s hs => by
    rcases hs with rfl | rfl <;>
    · unfold exampleEnergy
      norm_num

/-- 【中文】等号实例：同一能量泛函与同一行列式类，但精确能量取 $E_{\mathrm{exact}}=1$（真基态本身是
行列式）。于是 $E_{\mathrm{HF}}=1=E_{\mathrm{exact}}$，相关能为零。

[English] Equality instance: the same energy functional and the same determinant class, but the exact energy is
$E_{\mathrm{exact}}=1$ (the true ground state is itself a determinant). Then
$E_{\mathrm{HF}}=1=E_{\mathrm{exact}}$ and the correlation energy vanishes. -/
def exampleRayleighTight : HFRayleigh ℝ where
  energy := exampleEnergy
  admissible := fun _ => True
  Eexact := 1
  exact_le := fun s _ => by
    unfold exampleEnergy
    have h : 0 ≤ (s - 3) ^ 2 := sq_nonneg (s - 3)
    linarith
  IsDeterminant := fun s => s = 3 ∨ s = 5
  det_admissible := fun _ _ => trivial
  hf := 3
  hf_isDet := Or.inl rfl
  hf_optimal := fun s hs => by
    rcases hs with rfl | rfl <;>
    · unfold exampleEnergy
      norm_num

/-- 【中文】严格上界实例的 HF 能量为 $1$、精确能量为 $0$，故上界严格。

[English] In the strict-bound instance the HF energy is $1$ and the exact energy is $0$, so the bound is
strict. -/
theorem exampleRayleighStrict_bound :
    exampleRayleighStrict.Eexact < exampleRayleighStrict.EHF := by
  have h1 : exampleRayleighStrict.EHF = 1 := by
    simp [exampleRayleighStrict, HFRayleigh.EHF, exampleEnergy]
  have h0 : exampleRayleighStrict.Eexact = 0 := rfl
  linarith

/-- 【中文】严格上界实例的相关能严格为负。

[English] In the strict-bound instance the correlation energy is strictly negative. -/
theorem exampleRayleighStrict_correlationEnergy :
    exampleRayleighStrict.correlationEnergy < 0 := by
  have h1 : exampleRayleighStrict.EHF = 1 := by
    simp [exampleRayleighStrict, HFRayleigh.EHF, exampleEnergy]
  have h0 : exampleRayleighStrict.Eexact = 0 := rfl
  unfold HFRayleigh.correlationEnergy
  linarith

/-- 【中文】等号实例的相关能为零。

[English] In the equality instance the correlation energy is zero. -/
theorem exampleRayleighTight_correlationEnergy :
    exampleRayleighTight.correlationEnergy = 0 := by
  have h1 : exampleRayleighTight.EHF = 1 := by
    simp [exampleRayleighTight, HFRayleigh.EHF, exampleEnergy]
  have h0 : exampleRayleighTight.Eexact = 1 := rfl
  unfold HFRayleigh.correlationEnergy
  linarith

/-- 【中文】等号实例满足「精确基态本身是行列式」这一前提，故由
`HFRayleigh.hf_exact_of_determinant_ground` 得 HF 能量等于精确能量、相关能为零。

[English] The equality instance satisfies the premise "the exact ground state is itself a determinant", so
`HFRayleigh.hf_exact_of_determinant_ground` gives HF energy equal to the exact energy and vanishing
correlation energy. -/
theorem exampleRayleighTight_hf_exact :
    exampleRayleighTight.EHF = exampleRayleighTight.Eexact ∧
      exampleRayleighTight.correlationEnergy = 0 :=
  exampleRayleighTight.hf_exact_of_determinant_ground
    ⟨3, Or.inl rfl, by simp [exampleRayleighTight, exampleEnergy]⟩

end HFSCF

end LeftInterfacePart4

section LeftInterfacePart5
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

end LeftInterfacePart5
