/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Definitions.lean — 冻结轨道 Hartree–Fock 模型接口与定义 /
  frozen-orbital Hartree–Fock model interface and definitions

  【中文】本模块把 Theory Card 的 Koopmans 定理实现为一个“冻结轨道” Hartree–Fock 模型。
  卡片陈述：从闭壳层分子的占据自旋轨道 $k$ 移去一个电子（其余自旋轨道保持中性分子形式
  冻结不变）所需能量近似等于该轨道能量的负值：
  $$E^{+}(\mathrm{M}) - E_{HF}(\mathrm{M}) \approx -\varepsilon_k .$$
  本模型把其中的 Hartree–Fock 能量写成自旋轨道占据数 $n_i$ 的二次型
  $$E_{HF}(n) = \sum_i n_i h_{ii} + \frac{1}{2}\sum_{i,j} n_i n_j\, g_{ij},$$
  其中 $h_{ii}$ 是核心哈密顿量的对角元，$g_{ij} = J_{ij} - K_{ij}$ 是库仑积分减交换积分。
  Fock 轨道能量是 Fock 矩阵的对角元
  $$\varepsilon_k = h_{kk} + \sum_j n_j g_{kj}.$$
  * `OrbitalIntegrals` 携带 $h$、$g$，以及两条被卡片隐含使用的积分性质：
    对称性 $g_{ij}=g_{ji}$（`g_symm`）与自相互作用抵消 $g_{kk}=0$（`g_self`，即
    $J_{kk}=K_{kk}$）；它们使冻结轨道能量差恰好等于 $-\varepsilon_k$。
  * `IsOccupation` / `IsOccupied` / `IsVirtual` 描述闭壳层参考行列式的占据数
    $n_i\in\{0,1\}$：占据自旋轨道 $n_k=1$，虚轨道 $n_k=0$。
  * `occupationChange` 把轨道 $k$ 的占据数改变 $c$ 个电子；`removeOccupation`（$c=-1$）
    与 `addOccupation`（$c=+1$）分别是电离与电子附着所用的冻结占据向量。
  * `ionizationEnergyFrozen` 与 `electronAffinityFrozen` 是冻结轨道模型下的电离能
    $E^{+}_{frozen}-E_{HF}$ 与电子亲和势 $E_{HF}-E^{-}_{frozen}$。
  * `KoopmansBenchmark` 把精确（非冻结）离子能量、精确中性分子能量与中性 HF 能量放在
    一起，用于把卡片中的“$\approx$”分解为轨道弛豫误差与电子相关误差。

  【English】This module realizes the Theory Card's Koopmans theorem as a frozen-orbital
  Hartree–Fock model. The card states that removing an electron from occupied spin-orbital
  $k$ of a closed-shell molecule, keeping all other spin-orbitals frozen at their
  neutral-molecule forms, costs approximately the negative orbital energy:
  $$E^{+}(\mathrm{M}) - E_{HF}(\mathrm{M}) \approx -\varepsilon_k .$$
  The model writes the Hartree–Fock energy as a quadratic form in the spin-orbital
  occupations $n_i$,
  $$E_{HF}(n) = \sum_i n_i h_{ii} + \frac{1}{2}\sum_{i,j} n_i n_j\, g_{ij},$$
  where $h_{ii}$ is a diagonal core-Hamiltonian element and
  $g_{ij} = J_{ij} - K_{ij}$ is a Coulomb-minus-exchange integral. The Fock orbital energy is
  the diagonal Fock-matrix element
  $$\varepsilon_k = h_{kk} + \sum_j n_j g_{kj}.$$
  * `OrbitalIntegrals` carries $h$, $g$, and the two integral properties that the card uses
    implicitly: symmetry $g_{ij}=g_{ji}$ (`g_symm`) and self-interaction cancellation
    $g_{kk}=0$ (`g_self`, i.e. $J_{kk}=K_{kk}$). They make the frozen-orbital energy
    difference exactly $-\varepsilon_k$.
  * `IsOccupation` / `IsOccupied` / `IsVirtual` describe the occupation numbers
    $n_i\in\{0,1\}$ of a closed-shell reference determinant: occupied spin-orbitals have
    $n_k=1$ and virtual ones have $n_k=0$.
  * `occupationChange` changes the occupation of orbital $k$ by $c$ electrons;
    `removeOccupation` ($c=-1$) and `addOccupation` ($c=+1$) are the frozen occupation
    vectors used for ionization and electron attachment.
  * `ionizationEnergyFrozen` and `electronAffinityFrozen` are the frozen-orbital ionization
    energy $E^{+}_{frozen}-E_{HF}$ and electron affinity $E_{HF}-E^{-}_{frozen}$.
  * `KoopmansBenchmark` collects the exact (non-frozen) ion energy, the exact neutral energy,
    and the neutral HF energy, so that the card's "$\approx$" can be decomposed into an
    orbital-relaxation error and an electron-correlation error.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
open Finset

namespace Koopmans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】闭壳层 Hartree–Fock 参考行列式的积分数据：
* `h i` 是核心哈密顿量的对角元 $h_{ii}$（动能加核吸引）；
* `g i j` 是库仑减交换积分 $J_{ij}-K_{ij}$；
* `g_symm` 是 $g_{ij}=g_{ji}$；
* `g_self` 是自相互作用抵消 $g_{kk}=J_{kk}-K_{kk}=0$；
* `convention` 记录轨道能量的单位与参考态约定。

[English] Integral data of a closed-shell Hartree–Fock reference determinant:
* `h i` is the diagonal core-Hamiltonian element $h_{ii}$ (kinetic plus nuclear attraction);
* `g i j` is the Coulomb-minus-exchange integral $J_{ij}-K_{ij}$;
* `g_symm` is $g_{ij}=g_{ji}$;
* `g_self` is the self-interaction cancellation $g_{kk}=J_{kk}-K_{kk}=0$;
* `convention` records the unit and reference-state convention for orbital energies. -/
structure OrbitalIntegrals (ι : Type*) where
  h : ι → ℝ
  g : ι → ι → ℝ
  g_symm : ∀ i j, g i j = g j i
  g_self : ∀ i, g i i = 0
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "ε_k"
    unit := "Hartree (atomic units) or coherent SI energy"
    reference :=
      "Fock orbital energies of the neutral closed-shell Hartree–Fock reference determinant"
  }

/-- 【中文】占据数向量属于闭壳层参考行列式：每个自旋轨道要么占据（$n_i=1$），
要么为空（$n_i=0$）。

[English] The occupation vector belongs to a closed-shell reference determinant: every
spin-orbital is either occupied ($n_i=1$) or virtual ($n_i=0$). -/
def IsOccupation (n : ι → ℝ) : Prop := ∀ i, n i = 0 ∨ n i = 1

/-- 【中文】自旋轨道 `k` 在参考行列式中被占据：$n_k=1$。

[English] Spin-orbital `k` is occupied in the reference determinant: $n_k=1$. -/
def IsOccupied (n : ι → ℝ) (k : ι) : Prop := n k = 1

/-- 【中文】自旋轨道 `k` 在参考行列式中为空（虚轨道）：$n_k=0$。

[English] Spin-orbital `k` is virtual in the reference determinant: $n_k=0$. -/
def IsVirtual (n : ι → ℝ) (k : ι) : Prop := n k = 0

/-- 【中文】冻结轨道 Hartree–Fock 能量关于占据数的二次型
$$E_{HF}(n) = \sum_i n_i h_i + \frac{1}{2}\sum_{i,j} n_i n_j\, g_{ij}.$$
对闭壳层参考行列式 $n_i\in\{0,1\}$，这就是标准的自旋轨道 HF 能量。

[English] The frozen-orbital Hartree–Fock energy as a quadratic form in the occupations,
$$E_{HF}(n) = \sum_i n_i h_i + \frac{1}{2}\sum_{i,j} n_i n_j\, g_{ij}.$$
For a closed-shell reference determinant with $n_i\in\{0,1\}$ this is the standard
spin-orbital HF energy. -/
noncomputable def hfEnergy (W : OrbitalIntegrals ι) (n : ι → ℝ) : ℝ :=
  (∑ i, n i * W.h i) + (1 / 2 : ℝ) * ∑ i, ∑ j, n i * n j * W.g i j

/-- 【中文】Fock 轨道能量（Fock 矩阵的对角元）
$$\varepsilon_k = h_k + \sum_j n_j g_{kj}.$$

[English] The Fock orbital energy (diagonal Fock-matrix element)
$$\varepsilon_k = h_k + \sum_j n_j g_{kj}.$$ -/
def orbitalEnergy (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) : ℝ :=
  W.h k + ∑ j, n j * W.g k j

/-- 【中文】把轨道 `k` 的占据数改变 `c` 个电子的占据向量：
$$n'_i = n_i + c\,\delta_{ik}.$$
`c = -1` 表示移去一个电子，`c = +1` 表示增加一个电子。

[English] The occupation vector obtained by changing the occupation of orbital `k` by `c`
electrons:
$$n'_i = n_i + c\,\delta_{ik}.$$
`c = -1` removes one electron and `c = +1` adds one electron. -/
def occupationChange (n : ι → ℝ) (k : ι) (c : ℝ) : ι → ℝ :=
  fun i => n i + c * (if i = k then 1 else 0)

/-- 【中文】从轨道 `k` 移去一个电子后的冻结占据向量：$n'_k = n_k - 1$，其余不变。

[English] The frozen occupation vector after removing one electron from orbital `k`:
$n'_k = n_k - 1$, all other occupations unchanged. -/
def removeOccupation (n : ι → ℝ) (k : ι) : ι → ℝ := occupationChange n k (-1)

/-- 【中文】向轨道 `k` 增加一个电子后的冻结占据向量：$n'_k = n_k + 1$，其余不变。

[English] The frozen occupation vector after adding one electron to orbital `k`:
$n'_k = n_k + 1$, all other occupations unchanged. -/
def addOccupation (n : ι → ℝ) (k : ι) : ι → ℝ := occupationChange n k 1

/-- 【中文】冻结轨道模型中的电离能：$E^{+}_{frozen} - E_{HF}$，即移去一个电子后的
冻结离子能量与中性分子 HF 能量之差。

[English] The ionization energy in the frozen-orbital model: $E^{+}_{frozen} - E_{HF}$,
the difference between the frozen-ion energy after removing one electron and the neutral
HF energy. -/
noncomputable def ionizationEnergyFrozen (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) : ℝ :=
  hfEnergy W (removeOccupation n k) - hfEnergy W n

/-- 【中文】冻结轨道模型中的电子亲和势：$E_{HF} - E^{-}_{frozen}$，即中性分子 HF 能量
与增加一个电子后的冻结阴离子能量之差。

[English] The electron affinity in the frozen-orbital model: $E_{HF} - E^{-}_{frozen}$,
the difference between the neutral HF energy and the frozen-anion energy after adding one
electron. -/
noncomputable def electronAffinityFrozen (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) : ℝ :=
  hfEnergy W n - hfEnergy W (addOccupation n k)

/-- 【中文】Koopmans 误差分解的基准数据：冻结轨道模型的中性 HF 数据 `W`、`n`，以及
精确（非冻结、含轨道弛豫与电子相关）的离子能量 `E_ion_exact` 与中性分子能量
`E_neutral_exact`。这些精确能量是模型的输入参数，本结构不声称它们的具体数值。

[English] Benchmark data for the Koopmans error decomposition: the frozen-orbital neutral
HF data `W`, `n`, together with the exact (non-frozen, including orbital relaxation and
electron correlation) ion energy `E_ion_exact` and neutral-molecule energy
`E_neutral_exact`. These exact energies are input parameters; this structure makes no claim
about their numerical values. -/
structure KoopmansBenchmark (ι : Type*) [Fintype ι] where
  W : OrbitalIntegrals ι
  n : ι → ℝ
  isOccupation : IsOccupation n
  E_ion_exact : ℝ
  E_neutral_exact : ℝ

namespace KoopmansBenchmark

/-- 【中文】精确电离能 $I = E^{+}_{exact} - E_{exact}$。

[English] The exact ionization energy $I = E^{+}_{exact} - E_{exact}$. -/
def exactIonizationEnergy (B : KoopmansBenchmark ι) : ℝ :=
  B.E_ion_exact - B.E_neutral_exact

/-- 【中文】离子侧修正 $\Delta R = E^{+}_{exact} - E^{+}_{frozen}$：精确离子能量与冻结
离子 HF 能量之差。它汇总了离子轨道弛豫（离子重组）与离子相关能；物理上离子可以弛豫并
关联到更低的能量，故 $\Delta R \le 0$（该符号条件在定理中作为显式假设给出）。

[English] The ion-side correction
$\Delta R = E^{+}_{exact} - E^{+}_{frozen}$: the difference between the exact ion energy and
the frozen-ion HF energy. It collects the orbital relaxation (reorganization of the ion) and
the ion's correlation energy; physically the ion can relax and correlate to a lower energy, so
$\Delta R \le 0$ (this sign condition is an explicit hypothesis of the cancellation
theorems). -/
noncomputable def relaxationCorrection (B : KoopmansBenchmark ι) (k : ι) : ℝ :=
  B.E_ion_exact - hfEnergy B.W (removeOccupation B.n k)

/-- 【中文】中性侧电子相关修正 $\Delta C = E_{HF} - E_{exact}$：中性分子的 HF 能量相对
精确能量的偏差，即中性分子的 HF 相关能（通常 $\Delta C \ge 0$；该符号条件在定理中作为
显式假设给出）。

[English] The neutral-side electron-correlation correction
$\Delta C = E_{HF} - E_{exact}$: the deviation of the neutral HF energy from the exact energy,
i.e. the neutral-molecule HF correlation energy (usually $\Delta C \ge 0$; this sign condition
is an explicit hypothesis of the cancellation theorems). -/
noncomputable def correlationCorrection (B : KoopmansBenchmark ι) : ℝ :=
  hfEnergy B.W B.n - B.E_neutral_exact

/-- 【中文】Koopmans 误差：精确电离能与 Koopmans 估计 $-\varepsilon_k$ 之差
$$\eta_k = I - (-\varepsilon_k).$$

[English] The Koopmans error: the difference between the exact ionization energy and the
Koopmans estimate $-\varepsilon_k$,
$$\eta_k = I - (-\varepsilon_k).$$ -/
noncomputable def koopmansError (B : KoopmansBenchmark ι) (k : ι) : ℝ :=
  exactIonizationEnergy B - (-orbitalEnergy B.W B.n k)

end KoopmansBenchmark

end Koopmans
