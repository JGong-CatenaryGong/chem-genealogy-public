/-
  Møller–Plesset Perturbation Theory (TH-000067)
  — definitions, model structures, conventions / 定义、模型结构与约定.

  【中文】本文件建立 Møller–Plesset 二阶微扰论（MP2）的有限维代数模型：
  * 自旋轨道数据 `OrbitalData`：正则 Hartree–Fock 轨道能 `ε_p` 与
    反对称化双电子积分 `⟨ab||ij⟩`，并显式声明其在两个电子对上的反对称性；
  * 占据/虚轨道模型 `Model`：有限占据集 `occ`、虚轨道集 `vir` 与二者不交；
  * 未微扰能量 `E⁰ = ∑_{i∈occ} ε_i`、一级修正
    `E¹ = -½ ∑_{ij∈occ} ⟨ij||ij⟩`、Hartree–Fock 能量 `E_HF = E⁰ + E¹`；
  * 二级（MP2）相关能，采用无序对（四分之一求和）形式
    `E² = ¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|² / (ε_i+ε_j-ε_a-ε_b)`；
  * 卡片中的有序对形式 `doubleExcitationSum`
    `∑_{i<j∈occ} ∑_{a<b∈vir} |⟨ab||ij⟩|² / (ε_i+ε_j-ε_a-ε_b)`；
  * 冻核模型 `restrictOccupied` 与冻核相关能 `frozenCoreEnergy`；
  * 片段模型 `fragmentModel`，用于尺寸一致性（可加性）；
  * 共享 kernel 的 `PerturbationInterface` 桥接；
  * 具体见证模型 `Witness.model`（四个自旋轨道、两个占据、两个虚轨道）。

  【English】This file sets up the finite-dimensional algebraic model of
  second-order Møller–Plesset perturbation theory (MP2):
  * spin-orbital data `OrbitalData`: canonical Hartree–Fock orbital energies
    `ε_p` and antisymmetrized two-electron integrals `⟨ab||ij⟩`, with the
    antisymmetry in each electron pair stated explicitly;
  * occupied/virtual model `Model`: finite occupied set `occ`, virtual set
    `vir`, and their disjointness;
  * the unperturbed energy `E⁰ = ∑_{i∈occ} ε_i`, the first-order correction
    `E¹ = -½ ∑_{ij∈occ} ⟨ij||ij⟩`, and the Hartree–Fock energy
    `E_HF = E⁰ + E¹`;
  * the second-order (MP2) correlation energy in the unordered-pair
    (quarter-sum) form
    `E² = ¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|² / (ε_i+ε_j-ε_a-ε_b)`;
  * the card's ordered-pair form `doubleExcitationSum`
    `∑_{i<j∈occ} ∑_{a<b∈vir} |⟨ab||ij⟩|² / (ε_i+ε_j-ε_a-ε_b)`;
  * the frozen-core model `restrictOccupied` and energy `frozenCoreEnergy`;
  * the fragment model `fragmentModel`, used for size consistency (additivity);
  * a bridge to the shared kernel `PerturbationInterface`;
  * a concrete witness model `Witness.model` (four spin orbitals, two
    occupied, two virtual).

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open ChemLean.Kernel
open Finset
open scoped BigOperators

namespace MP2

/-! ## Conventions / 约定 -/

/-- 【中文】正则 Hartree–Fock 自旋轨道能 `ε_p` 的单位与参考约定：
能量单位取 hartree 或相干 SI 焦耳；按 Aufbau 约定占据轨道能低于虚轨道能。

[English] Unit and reference convention for canonical Hartree–Fock
spin-orbital energies `ε_p`: energies are in hartree or coherent SI joule;
in the Aufbau convention occupied orbital energies lie below virtual ones. -/
def orbitalEnergyConvention : QuantityConvention :=
  { symbol := "ε_p"
    unit := "hartree or coherent SI joule"
    reference := "canonical Hartree–Fock spin-orbital eigenvalues (Aufbau ordering)" }

/-- 【中文】反对称化双电子积分 `⟨ab||ij⟩` 的单位与参考约定：
能量单位取 hartree 或相干 SI 焦耳；指标 `i,j` 为占据自旋轨道，`a,b` 为虚自旋轨道，
采用物理学家习惯的 `⟨ab||ij⟩ = ⟨ab|ij⟩ - ⟨ab|ji⟩`。

[English] Unit and reference convention for antisymmetrized two-electron
integrals `⟨ab||ij⟩`: energies are in hartree or coherent SI joule; `i,j`
label occupied spin orbitals and `a,b` virtual ones, with the physicist's
convention `⟨ab||ij⟩ = ⟨ab|ij⟩ - ⟨ab|ji⟩`. -/
def twoElectronIntegralConvention : QuantityConvention :=
  { symbol := "⟨ab||ij⟩"
    unit := "hartree or coherent SI joule"
    reference := "antisymmetrized two-electron integrals in the canonical HF spin-orbital basis" }

/-! ## Spin-orbital data / 自旋轨道数据 -/

/-- 【中文】自旋轨道数据。`eps p` 是正则 HF 轨道能 `ε_p`；`eri a b i j` 是
反对称化双电子积分 `⟨ab||ij⟩`。两个字段 `eri_swap1`、`eri_swap2` 显式声明
反对称化积分在两个电子对上的反对称性：
`⟨ab||ij⟩ = -⟨ba||ij⟩ = -⟨ab||ji⟩`。

[English] Spin-orbital data. `eps p` is the canonical HF orbital energy
`ε_p`; `eri a b i j` is the antisymmetrized two-electron integral
`⟨ab||ij⟩`. The fields `eri_swap1` and `eri_swap2` state explicitly the
antisymmetry of the antisymmetrized integral in each electron pair:
`⟨ab||ij⟩ = -⟨ba||ij⟩ = -⟨ab||ji⟩`. -/
structure OrbitalData (ι : Type*) where
  /-- Canonical HF orbital energy `ε_p`. / 正则 HF 轨道能 `ε_p`。 -/
  eps : ι → ℝ
  /-- Antisymmetrized integral `⟨ab||ij⟩`. / 反对称化积分 `⟨ab||ij⟩`。 -/
  eri : ι → ι → ι → ι → ℝ
  /-- `⟨ab||ij⟩ = -⟨ba||ij⟩`. / 第一电子对反对称。 -/
  eri_swap1 : ∀ a b i j : ι, eri a b i j = - eri b a i j
  /-- `⟨ab||ij⟩ = -⟨ab||ji⟩`. / 第二电子对反对称。 -/
  eri_swap2 : ∀ a b i j : ι, eri a b i j = - eri a b j i

/-- 【中文】MP2 模型：有限自旋轨道指标类型 `ι`，占据轨道集 `occ`，虚轨道集
`vir`，二者不交。轨道能与积分来自 `OrbitalData`。模型不假定占据能级一定低于
虚能级；这一“能隙”条件在需要它的定理中作为显式假设 `HasGap` 出现。

[English] MP2 model: a finite spin-orbital index type `ι`, an occupied set
`occ`, a virtual set `vir`, and their disjointness. Orbital energies and
integrals come from `OrbitalData`. The model does not assume that all
occupied levels lie below all virtual levels; that gap condition appears as
the explicit hypothesis `HasGap` in the theorems that need it. -/
structure Model (ι : Type*) [Fintype ι] [DecidableEq ι] extends OrbitalData ι where
  /-- Occupied spin orbitals. / 占据自旋轨道集。 -/
  occ : Finset ι
  /-- Virtual (unoccupied) spin orbitals. / 虚自旋轨道集。 -/
  vir : Finset ι
  /-- Occupied and virtual sets are disjoint. / 占据集与虚集不交。 -/
  occ_disjoint_vir : Disjoint occ vir

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Energies / 能量 -/

/-- 【中文】未微扰能量 `E⁰ = ∑_{i∈occ} ε_i`，即 Fock 算符之和
`Ĥ₀ = ∑_i f̂(i)` 在 HF 参考行列式上的本征值（占据轨道能之和）。

[English] Unperturbed energy `E⁰ = ∑_{i∈occ} ε_i`, the eigenvalue of the sum
of Fock operators `Ĥ₀ = ∑_i f̂(i)` on the HF reference determinant (the sum
of occupied orbital energies). -/
noncomputable def zerothOrderEnergy (M : Model ι) : ℝ := ∑ i ∈ M.occ, M.eps i

/-- 【中文】一级修正 `E¹ = -½ ∑_{i,j∈occ} ⟨ij||ij⟩`。这是涨落势
`Ĥ' = Ĥ - Ĥ₀` 在 HF 参考行列式上的期望值；与 `E⁰` 相加即 Hartree–Fock 能量。

[English] First-order correction `E¹ = -½ ∑_{i,j∈occ} ⟨ij||ij⟩`. This is the
expectation value of the fluctuation potential `Ĥ' = Ĥ - Ĥ₀` in the HF
reference determinant; added to `E⁰` it gives the Hartree–Fock energy. -/
noncomputable def firstOrderEnergy (M : Model ι) : ℝ :=
  -(1 / 2) * ∑ i ∈ M.occ, ∑ j ∈ M.occ, M.eri i j i j

/-- 【中文】Hartree–Fock 能量 `E_HF = E⁰ + E¹`。一级修正把未微扰能量
`E⁰ = ∑ ε_i` 转化为 HF 能量。

[English] Hartree–Fock energy `E_HF = E⁰ + E¹`. The first-order correction
converts the unperturbed energy `E⁰ = ∑ ε_i` into the HF energy. -/
noncomputable def hartreeFockEnergy (M : Model ι) : ℝ :=
  M.zerothOrderEnergy + M.firstOrderEnergy

/-- 【中文】双激发能量分母
`Δ_{ij}^{ab} = ε_i + ε_j - ε_a - ε_b`。在标准能隙条件下它为负。

[English] Double-excitation energy denominator
`Δ_{ij}^{ab} = ε_i + ε_j - ε_a - ε_b`. It is negative under the canonical
gap condition. -/
noncomputable def excitationDenominator (M : Model ι) (i j a b : ι) : ℝ :=
  M.eps i + M.eps j - M.eps a - M.eps b

/-- 【中文】二级（MP2）相关能，采用无序对（四分之一求和）形式
`E² = ¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|² / Δ_{ij}^{ab}`。
由于反对称化积分满足 `⟨ab||ii⟩ = 0 = ⟨aa||ij⟩`，对角项自动消失；在反对称性
下该式等价于卡片的有序对公式（见 `secondOrderEnergy_eq_doubleExcitationSum`）。

[English] Second-order (MP2) correlation energy in the unordered-pair
(quarter-sum) form
`E² = ¼ ∑_{i,j∈occ} ∑_{a,b∈vir} |⟨ab||ij⟩|² / Δ_{ij}^{ab}`.
Because antisymmetrized integrals satisfy `⟨ab||ii⟩ = 0 = ⟨aa||ij⟩`, diagonal
terms vanish automatically; under antisymmetry this equals the card's
ordered-pair formula (see `secondOrderEnergy_eq_doubleExcitationSum`). -/
noncomputable def secondOrderEnergy (M : Model ι) : ℝ :=
  (1 / 4) * ∑ i ∈ M.occ, ∑ j ∈ M.occ, ∑ a ∈ M.vir, ∑ b ∈ M.vir,
    (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b

/-- 【中文】MP2 总能量 `E_MP2 = E_HF + E²`。这是 Rayleigh–Schrödinger
展开在 `λ = 1` 处的二阶截断。

[English] Total MP2 energy `E_MP2 = E_HF + E²`. This is the
Rayleigh–Schrödinger expansion truncated at second order and evaluated at
`λ = 1`. -/
noncomputable def mp2TotalEnergy (M : Model ι) : ℝ :=
  M.hartreeFockEnergy + M.secondOrderEnergy

/-- 【中文】标准能隙条件：每个占据轨道能都严格低于每个虚轨道能，
`∀ i∈occ, a∈vir, ε_i < ε_a`。它保证所有双激发分母为负。

[English] Canonical gap condition: every occupied orbital energy is strictly
below every virtual orbital energy, `∀ i∈occ, a∈vir, ε_i < ε_a`. It
guarantees that all double-excitation denominators are negative. -/
def HasGap (M : Model ι) : Prop := ∀ i ∈ M.occ, ∀ a ∈ M.vir, M.eps i < M.eps a

/-! ## Kernel interface / 共享 kernel 接口 -/

/-- 【中文】把 MP2 的 Rayleigh–Schrödinger 系数 `E⁰, E¹, E²` 打包为共享
kernel 结构 `ChemLean.Kernel.PerturbationInterface`，从而 `approxEnergy`
给出 `E(λ) = E⁰ + λE¹ + λ²E²`。

[English] Packages the MP2 Rayleigh–Schrödinger coefficients `E⁰, E¹, E²`
into the shared kernel structure `ChemLean.Kernel.PerturbationInterface`, so
that `approxEnergy` gives `E(λ) = E⁰ + λE¹ + λ²E²`. -/
noncomputable def perturbationInterface (M : Model ι) : PerturbationInterface :=
  { E0 := M.zerothOrderEnergy
    E1 := M.firstOrderEnergy
    E2 := M.secondOrderEnergy }

/-! ## Ordered-pair (card) form / 有序对（卡片）形式 -/

/-- 【中文】卡片中的 MP2 双激发求和（有序对形式）：
`∑_{i<j∈occ} ∑_{a<b∈vir} |⟨ab||ij⟩|² / (ε_i+ε_j-ε_a-ε_b)`。
指标类型需要线性序以书写 `i < j` 与 `a < b`。

[English] The card's MP2 double-excitation sum (ordered-pair form):
`∑_{i<j∈occ} ∑_{a<b∈vir} |⟨ab||ij⟩|² / (ε_i+ε_j-ε_a-ε_b)`.
The index type carries a linear order so that `i < j` and `a < b` make
sense. -/
noncomputable def doubleExcitationSum (M : Model ι) [LinearOrder ι] : ℝ :=
  ∑ i ∈ M.occ, ∑ j ∈ M.occ,
    if i < j then
      (∑ a ∈ M.vir, ∑ b ∈ M.vir,
        if a < b then
          (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b
        else 0)
    else 0

/-! ## Frozen core / 冻核 -/

/-- 【中文】把占据轨道集替换为价轨道集 `val`（并保留原虚轨道集与全部积分）。
这是冻核 MP2(FC) 的模型：只有价电子被关联。要求 `val ⊆ occ`。

[English] Replaces the occupied set by a valence set `val` (keeping the
original virtual set and all integrals). This is the frozen-core MP2(FC)
model: only valence electrons are correlated. Requires `val ⊆ occ`. -/
def restrictOccupied (M : Model ι) (val : Finset ι) (hval : val ⊆ M.occ) : Model ι where
  eps := M.eps
  eri := M.eri
  eri_swap1 := M.eri_swap1
  eri_swap2 := M.eri_swap2
  occ := val
  vir := M.vir
  occ_disjoint_vir := by
    rw [Finset.disjoint_left]
    intro x hx hv
    exact (Finset.disjoint_left.mp M.occ_disjoint_vir) (hval hx) hv

/-- 【中文】冻核 MP2(FC) 相关能：在价占据集 `val` 上求二级相关能。
若 `val = occ` 则退化为全 MP2 相关能。

[English] Frozen-core MP2(FC) correlation energy: the second-order
correlation energy summed over the valence occupied set `val`. If
`val = occ` it reduces to the full MP2 correlation energy. -/
noncomputable def frozenCoreEnergy (M : Model ι) (val : Finset ι) (hval : val ⊆ M.occ) : ℝ :=
  (M.restrictOccupied val hval).secondOrderEnergy

/-! ## Fragment model / 片段模型 -/

/-- 【中文】按谓词 `p` 取片段：占据集与虚集都限制为满足 `p` 的轨道，轨道能
与积分保持不变。用于陈述尺寸一致性（可加性）。

[English] Fragment by a predicate `p`: both the occupied and virtual sets are
restricted to orbitals satisfying `p`, while energies and integrals are
unchanged. Used to state size consistency (additivity). -/
def fragmentModel (M : Model ι) (p : ι → Prop) [DecidablePred p] : Model ι where
  eps := M.eps
  eri := M.eri
  eri_swap1 := M.eri_swap1
  eri_swap2 := M.eri_swap2
  occ := M.occ.filter p
  vir := M.vir.filter p
  occ_disjoint_vir := by
    rw [Finset.disjoint_left]
    intro x hx hv
    simp only [Finset.mem_filter] at hx hv
    exact (Finset.disjoint_left.mp M.occ_disjoint_vir) hx.1 hv.1

end Model

/-! ## Basic lemmas / 基本引理 -/

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】反对称化积分在对角（同一占据指标两次）处为零：
`⟨ab||ii⟩ = 0`。

[English] The antisymmetrized integral vanishes when the two occupied
indices coincide: `⟨ab||ii⟩ = 0`. -/
lemma eri_self_virtual (M : Model ι) (a i j : ι) : M.eri a a i j = 0 := by
  have h := M.eri_swap1 a a i j
  linarith

/-- 【中文】反对称化积分在对角（同一虚指标两次）处为零：
`⟨aa||ij⟩ = 0`。

[English] The antisymmetrized integral vanishes when the two virtual
indices coincide: `⟨aa||ij⟩ = 0`. -/
lemma eri_self_occupied (M : Model ι) (a b i : ι) : M.eri a b i i = 0 := by
  have h := M.eri_swap2 a b i i
  linarith

/-- 【中文】在能隙条件下，双激发分母严格为负。

[English] Under the gap condition the double-excitation denominator is
strictly negative. -/
lemma excitationDenominator_neg (M : Model ι) (hgap : M.HasGap)
    {i j a b : ι} (hi : i ∈ M.occ) (hj : j ∈ M.occ)
    (ha : a ∈ M.vir) (hb : b ∈ M.vir) :
    M.excitationDenominator i j a b < 0 := by
  unfold excitationDenominator
  have h1 := hgap i hi a ha
  have h2 := hgap j hj b hb
  linarith

/-- 【中文】能隙条件下每个双激发项非正：
`|⟨ab||ij⟩|² / Δ_{ij}^{ab} ≤ 0`。

[English] Under the gap condition every double-excitation term is
nonpositive: `|⟨ab||ij⟩|² / Δ_{ij}^{ab} ≤ 0`. -/
lemma doubleExcitationTerm_nonpos (M : Model ι) (hgap : M.HasGap)
    {i j a b : ι} (hi : i ∈ M.occ) (hj : j ∈ M.occ)
    (ha : a ∈ M.vir) (hb : b ∈ M.vir) :
    (M.eri a b i j) ^ 2 / M.excitationDenominator i j a b ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (le_of_lt (M.excitationDenominator_neg hgap hi hj ha hb))

end Model

end MP2
