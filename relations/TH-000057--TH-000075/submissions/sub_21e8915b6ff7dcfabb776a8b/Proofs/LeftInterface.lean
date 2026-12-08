/-
  Interface copy — LEFT endpoint / 左侧接口副本  (single-file consolidation)

  theory_no : TH-000057 (version 3)
  submission_id : sub_55ad259f78d8666f69d1a8c1
  origin files : Definitions.lean, Proofs/Core.lean, Proofs/Checks.lean, Statements.lean

  Declarations are reproduced verbatim from the accepted artifact; the four origin
  modules are concatenated into this single file (imports hoisted to the top, each
  `namespace ... end` block kept intact) so that every accepted declaration is
  declared exactly once, here, and in no other file of this package.
  声明名、签名与证明体均按被接受工件原文保留，未作任何改动；四个原模块按
  Definitions → Proofs/Core → Proofs/Checks → Statements 的顺序拼接为一个文件，
  import 行上移到文件头，各 `namespace ... end` 块原样保留。
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-
  Interface copy — LEFT endpoint / 左侧接口副本

  theory_no : TH-000057 (version 3)
  submission_id : sub_55ad259f78d8666f69d1a8c1
  origin file : Definitions.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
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

/-
  Interface copy — LEFT endpoint / 左侧接口副本

  theory_no : TH-000057 (version 3)
  submission_id : sub_55ad259f78d8666f69d1a8c1
  origin file : Proofs/Core.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Proofs/Core.lean — 冻结轨道能量差的核心代数 /
  core algebra of the frozen-orbital energy difference

  【中文】本模块证明 Koopmans 定理的代数核心：对任意占据数向量 $n$、任意轨道 $k$ 与
  任意占据改变量 $c$，
  $$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n).$$
  其中 $E_{HF}$ 是二次型
  $$E_{HF}(n) = \sum_i n_i h_i + \frac{1}{2}\sum_{i,j} n_i n_j g_{ij},$$
  $\varepsilon_k(n) = h_k + \sum_j n_j g_{kj}$。证明只用两条积分性质：对称性
  $g_{ij}=g_{ji}$ 与自相互作用抵消 $g_{kk}=0$。取 $c=-1$ 得到电离恒等式
  $E^{+}_{frozen}-E_{HF}=-\varepsilon_k$，取 $c=+1$ 得到电子附着恒等式
  $E^{-}_{frozen}-E_{HF}=+\varepsilon_k$。

  【English】This module proves the algebraic core of Koopmans' theorem: for any occupation
  vector $n$, any orbital $k$, and any occupation change $c$,
  $$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n),$$
  where $E_{HF}$ is the quadratic form
  $$E_{HF}(n) = \sum_i n_i h_i + \frac{1}{2}\sum_{i,j} n_i n_j g_{ij},$$
  and $\varepsilon_k(n) = h_k + \sum_j n_j g_{kj}$. The proof uses only the two integral
  properties: symmetry $g_{ij}=g_{ji}$ and self-interaction cancellation $g_{kk}=0$.
  Taking $c=-1$ gives the ionization identity $E^{+}_{frozen}-E_{HF}=-\varepsilon_k$;
  taking $c=+1$ gives the electron-attachment identity $E^{-}_{frozen}-E_{HF}=+\varepsilon_k$.
-/

open scoped BigOperators
open Finset

namespace Koopmans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】单个 delta 与函数的内积：$\sum_i \delta_{ik} f_i = f_k$。

[English] Inner product of a single delta with a function: $\sum_i \delta_{ik} f_i = f_k$. -/
theorem sum_delta_mul (f : ι → ℝ) (k : ι) :
    (∑ i, (if i = k then (1 : ℝ) else 0) * f i) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- 【中文】左 delta 的二次型求和：$\sum_{i,j}\delta_{ik} n_j g_{ij} = \sum_j n_j g_{kj}$。

[English] Quadratic sum with a left delta:
$\sum_{i,j}\delta_{ik} n_j g_{ij} = \sum_j n_j g_{kj}$. -/
theorem sum_delta_left (n : ι → ℝ) (g : ι → ι → ℝ) (k : ι) :
    (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * n j * g i j) = ∑ j, n j * g k j := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- 【中文】右 delta 的二次型求和：$\sum_{i,j} n_i \delta_{jk} g_{ij} = \sum_i n_i g_{ik}$。

[English] Quadratic sum with a right delta:
$\sum_{i,j} n_i \delta_{jk} g_{ij} = \sum_i n_i g_{ik}$. -/
theorem sum_delta_right (n : ι → ℝ) (g : ι → ι → ℝ) (k : ι) :
    (∑ i, ∑ j, n i * (if j = k then (1 : ℝ) else 0) * g i j) = ∑ i, n i * g i k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- 【中文】双 delta 的二次型求和：$\sum_{i,j}\delta_{ik}\delta_{jk} g_{ij} = g_{kk}$。

[English] Quadratic sum with two deltas:
$\sum_{i,j}\delta_{ik}\delta_{jk} g_{ij} = g_{kk}$. -/
theorem sum_delta_both (g : ι → ι → ℝ) (k : ι) :
    (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * g i j)
      = g k k := by
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

omit [DecidableEq ι] in
/-- 【中文】交换求和指标并利用 $g_{ij}=g_{ji}$：
$\sum_i n_i g_{ik} = \sum_i n_i g_{ki}$。

[English] Swap the summation index using $g_{ij}=g_{ji}$:
$\sum_i n_i g_{ik} = \sum_i n_i g_{ki}$. -/
theorem sum_g_symm (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    (∑ i, n i * W.g i k) = ∑ i, n i * W.g k i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [W.g_symm i k]

/-- 【中文】**核心代数恒等式**：把轨道 `k` 的占据数改变 $c$ 个电子，冻结轨道的 HF 能量
变化恰好是 $c\,\varepsilon_k$：
$$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n).$$

证明把二次型按 $c$ 展开：一次项由左、右 delta 求和给出，用 $g_{ij}=g_{ji}$ 合并为
$2c\sum_j n_j g_{kj}$；二次项是 $c^2 g_{kk}$，由自相互作用抵消 $g_{kk}=0$ 消失；再加上
核心哈密顿量的线性项 $c\,h_k$，即得 $c(h_k+\sum_j n_j g_{kj}) = c\,\varepsilon_k$。

[English] **Core algebraic identity**: changing the occupation of orbital `k` by `c`
electrons changes the frozen-orbital HF energy exactly by $c\,\varepsilon_k$:
$$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n).$$

The proof expands the quadratic form in powers of $c$: the linear terms come from the left
and right delta sums and combine, using $g_{ij}=g_{ji}$, into $2c\sum_j n_j g_{kj}$; the
quadratic term is $c^2 g_{kk}$ and vanishes by self-interaction cancellation $g_{kk}=0$;
adding the linear core-Hamiltonian term $c\,h_k$ gives
$c(h_k+\sum_j n_j g_{kj}) = c\,\varepsilon_k$. -/
theorem hfEnergy_occupationChange (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) (c : ℝ) :
    hfEnergy W (occupationChange n k c) - hfEnergy W n = c * orbitalEnergy W n k := by
  have hlin : (∑ i, occupationChange n k c i * W.h i)
      = (∑ i, n i * W.h i) + c * W.h k := by
    have hpt : ∀ i, occupationChange n k c i * W.h i
        = n i * W.h i + c * ((if i = k then (1 : ℝ) else 0) * W.h i) := by
      intro i
      simp only [occupationChange]
      ring
    calc
      (∑ i, occupationChange n k c i * W.h i)
          = ∑ i, (n i * W.h i + c * ((if i = k then (1 : ℝ) else 0) * W.h i)) := by
            exact Finset.sum_congr rfl (fun i _ => hpt i)
      _ = (∑ i, n i * W.h i) + c * W.h k := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_delta_mul]
  have hquad : (∑ i, ∑ j, occupationChange n k c i * occupationChange n k c j * W.g i j)
      = (∑ i, ∑ j, n i * n j * W.g i j)
        + c * (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * n j * W.g i j)
        + c * (∑ i, ∑ j, n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
        + c ^ 2 * (∑ i, ∑ j,
            (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * W.g i j) := by
    have hpt : ∀ i j, occupationChange n k c i * occupationChange n k c j * W.g i j
        = n i * n j * W.g i j
          + c * ((if i = k then (1 : ℝ) else 0) * n j * W.g i j)
          + c * (n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
          + c ^ 2 * ((if i = k then (1 : ℝ) else 0) *
              (if j = k then (1 : ℝ) else 0) * W.g i j) := by
      intro i j
      simp only [occupationChange]
      ring
    calc
      (∑ i, ∑ j, occupationChange n k c i * occupationChange n k c j * W.g i j)
          = ∑ i, ∑ j, (n i * n j * W.g i j
              + c * ((if i = k then (1 : ℝ) else 0) * n j * W.g i j)
              + c * (n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
              + c ^ 2 * ((if i = k then (1 : ℝ) else 0) *
                  (if j = k then (1 : ℝ) else 0) * W.g i j)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hpt i j
      _ = (∑ i, ∑ j, n i * n j * W.g i j)
            + c * (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * n j * W.g i j)
            + c * (∑ i, ∑ j, n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
            + c ^ 2 * (∑ i, ∑ j,
                (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * W.g i j) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hfEnergy, hfEnergy, hlin, hquad, orbitalEnergy]
  rw [sum_delta_left, sum_delta_right, sum_g_symm, sum_delta_both, W.g_self k]
  ring

/-- 【中文】**冻结轨道电离恒等式**：从占据自旋轨道 `k` 移去一个电子（其余轨道冻结），
HF 能量变化等于该轨道能量的负值：
$$E_{HF}(n-\delta_k) - E_{HF}(n) = -\varepsilon_k(n).$$

[English] **Frozen-orbital ionization identity**: removing one electron from occupied
spin-orbital `k` while freezing the other orbitals changes the HF energy by the negative of
the orbital energy:
$$E_{HF}(n-\delta_k) - E_{HF}(n) = -\varepsilon_k(n).$$ -/
theorem hfEnergy_removeOccupation (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    hfEnergy W (removeOccupation n k) - hfEnergy W n = - orbitalEnergy W n k := by
  simpa [removeOccupation] using hfEnergy_occupationChange W n k (-1)

/-- 【中文】**冻结轨道电子附着恒等式**：向自旋轨道 `k` 增加一个电子（其余轨道冻结），
HF 能量变化等于该轨道能量的正值：
$$E_{HF}(n+\delta_k) - E_{HF}(n) = \varepsilon_k(n).$$

[English] **Frozen-orbital electron-attachment identity**: adding one electron to
spin-orbital `k` while freezing the other orbitals changes the HF energy by the positive
orbital energy:
$$E_{HF}(n+\delta_k) - E_{HF}(n) = \varepsilon_k(n).$$ -/
theorem hfEnergy_addOccupation (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    hfEnergy W (addOccupation n k) - hfEnergy W n = orbitalEnergy W n k := by
  simpa [addOccupation] using hfEnergy_occupationChange W n k 1

end Koopmans

/-
  Interface copy — LEFT endpoint / 左侧接口副本

  theory_no : TH-000057 (version 3)
  submission_id : sub_55ad259f78d8666f69d1a8c1
  origin file : Proofs/Checks.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Proofs/Checks.lean — 非平凡性检查与假设必要性 / nontriviality and hypothesis-necessity checks

  【中文】本模块给出具体数值见证，说明 Koopmans 恒等式不是定义展开，并说明
  `g_self`（自相互作用抵消）与 `g_symm`（积分对称性）两条前提不可去掉：
  * `demo_ionization`：双自旋轨道模型 $h=(1,2)$、$g_{01}=g_{10}=3$、$n=(1,1)$ 的
    HF 能量为 $6$；从轨道 $1$ 移去一个电子后能量为 $1$，差为 $-5$，而
    $-\varepsilon_1=-5$；
  * `demo_energy_values`：显式给出上述两个能量值 $6$ 与 $1$，表明恒等式两端都不是零；
  * `demo_affinity` 与 `demo_affinity_value`：在 $n=(1,0)$ 的虚轨道 $1$ 上增加电子，
    能量差为 $+5=\varepsilon_1$，故冻结电子亲和势为 $-5=-\varepsilon_1$；
  * `selfInteraction_breaks_koopmans`：单轨道 $h=1$、$g_{11}=5$（非零自相互作用）时
    冻结能量差为 $-3.5$，而 $-\varepsilon_1=-6$，恒等式失败；
  * `asymmetric_g_breaks_koopmans`：双轨道 $g_{01}=1$、$g_{10}=2$（不对称）时冻结能量差为
    $-1.5$，而 $-\varepsilon_1=-2$，恒等式失败。

  【English】This module gives concrete numerical witnesses showing that the Koopmans identity
  is not a definitional unfolding, and that the premises `g_self` (self-interaction
  cancellation) and `g_symm` (integral symmetry) cannot be dropped:
  * `demo_ionization`: for the two-spin-orbital model $h=(1,2)$, $g_{01}=g_{10}=3$,
    $n=(1,1)$ the HF energy is $6$; after removing one electron from orbital $1$ the energy
    is $1$, so the difference is $-5$, while $-\varepsilon_1=-5$;
  * `demo_energy_values`: explicitly records the two energy values $6$ and $1$, showing that
    neither side of the identity is trivially zero;
  * `demo_affinity` and `demo_affinity_value`: adding an electron to the virtual orbital $1$
    of $n=(1,0)$ changes the energy by $+5=\varepsilon_1$, so the frozen electron affinity is
    $-5=-\varepsilon_1$;
  * `selfInteraction_breaks_koopmans`: for one orbital with $h=1$ and $g_{11}=5$ (nonzero
    self-interaction) the frozen energy difference is $-3.5$, while $-\varepsilon_1=-6$; the
    identity fails;
  * `asymmetric_g_breaks_koopmans`: for two orbitals with $g_{01}=1$ and $g_{10}=2$
    (asymmetric) the frozen energy difference is $-1.5$, while $-\varepsilon_1=-2$; the
    identity fails.
-/

open scoped BigOperators
open Finset

namespace Koopmans

/-! ### 具体双轨道模型 / concrete two-orbital model -/

/-- 【中文】核心哈密顿量对角元 $h=(1,2)$。 [English] Core-Hamiltonian diagonal $h=(1,2)$. -/
def demoH : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

/-- 【中文】库仑减交换积分 $g_{ij}=0$（$i=j$）、$g_{ij}=3$（$i\ne j$）。
    [English] Coulomb-minus-exchange integrals $g_{ij}=0$ for $i=j$ and $g_{ij}=3$ for
    $i\ne j$. -/
def demoG : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 3

/-- 【中文】满足 `g_symm` 与 `g_self` 的具体积分模型。
    [English] Concrete integral model satisfying `g_symm` and `g_self`. -/
def demoW : OrbitalIntegrals (Fin 2) where
  h := demoH
  g := demoG
  g_symm := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [demoG]
  g_self := by
    intro i
    fin_cases i <;> norm_num [demoG]

/-- 【中文】双占据占据向量 $n=(1,1)$。 [English] Doubly occupied occupation vector $n=(1,1)$. -/
def demoN : Fin 2 → ℝ := fun _ => 1

/-- 【中文】`demoN` 是合法的闭壳层占据向量。 [English] `demoN` is a valid closed-shell
occupation vector. -/
theorem demoN_isOccupation : IsOccupation demoN := fun _ => Or.inr rfl

/-- 【中文】`demoN` 在任一自旋轨道上都是占据的。
    [English] `demoN` is occupied on every spin-orbital. -/
theorem demoN_isOccupied (k : Fin 2) : IsOccupied demoN k := rfl

/-- 【中文】主恒等式的具体数值见证：$n=(1,1)$、$h=(1,2)$、$g_{01}=g_{10}=3$ 时，
从轨道 $1$ 移去一个电子的冻结能量差为 $-5$，恰好等于 $-\varepsilon_1$。
    [English] Concrete numerical witness for the primary identity: for $n=(1,1)$,
    $h=(1,2)$, $g_{01}=g_{10}=3$, the frozen energy difference for removing one electron from
    orbital $1$ is $-5$, exactly $-\varepsilon_1$. -/
theorem demo_ionization :
    hfEnergy demoW (removeOccupation demoN 1) - hfEnergy demoW demoN = -5 := by
  norm_num [hfEnergy, removeOccupation, occupationChange, demoW, demoH, demoG, demoN,
    Fin.sum_univ_two]

/-- 【中文】同一模型中两个能量值分别为 $6$（中性）与 $1$（冻结离子），说明恒等式两端
都不是零，`demo_ionization` 不是平凡等式。
    [English] In the same model the two energies are $6$ (neutral) and $1$ (frozen ion),
    showing that neither side of the identity is zero and `demo_ionization` is not a trivial
    equality. -/
theorem demo_energy_values :
    hfEnergy demoW demoN = 6 ∧ hfEnergy demoW (removeOccupation demoN 1) = 1 := by
  constructor
  · norm_num [hfEnergy, demoW, demoH, demoG, demoN, Fin.sum_univ_two]
  · norm_num [hfEnergy, removeOccupation, occupationChange, demoW, demoH, demoG, demoN,
      Fin.sum_univ_two]

/-! ### 虚轨道上的电子亲和势 / electron affinity on a virtual orbital -/

/-- 【中文】单占据占据向量 $n=(1,0)$：轨道 $0$ 占据，轨道 $1$ 为空。
    [English] Singly occupied occupation vector $n=(1,0)$: orbital $0$ is occupied and
    orbital $1$ is virtual. -/
def demoOcc : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- 【中文】`demoOcc` 是合法的闭壳层占据向量。 [English] `demoOcc` is a valid closed-shell
occupation vector. -/
theorem demoOcc_isOccupation : IsOccupation demoOcc := by
  intro i
  fin_cases i
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- 【中文】轨道 `1` 在 `demoOcc` 中是虚轨道。 [English] Orbital `1` is virtual in `demoOcc`. -/
theorem demoOcc_isVirtual : IsVirtual demoOcc 1 := by
  norm_num [IsVirtual, demoOcc]

/-- 【中文】向虚轨道 $1$ 增加一个电子，冻结能量差为 $+5=\varepsilon_1$。
    [English] Adding one electron to the virtual orbital $1$ gives the frozen energy
    difference $+5=\varepsilon_1$. -/
theorem demo_affinity :
    hfEnergy demoW (addOccupation demoOcc 1) - hfEnergy demoW demoOcc = 5 := by
  norm_num [hfEnergy, addOccupation, occupationChange, demoW, demoH, demoG, demoOcc,
    Fin.sum_univ_two]

/-- 【中文】冻结电子亲和势 $E_{HF}-E^{-}_{frozen}=-5=-\varepsilon_1$ 的具体数值见证。
    [English] Concrete numerical witness for the frozen electron affinity
    $E_{HF}-E^{-}_{frozen}=-5=-\varepsilon_1$. -/
theorem demo_affinity_value :
    electronAffinityFrozen demoW demoOcc 1 = -5 := by
  norm_num [electronAffinityFrozen, hfEnergy, addOccupation, occupationChange, demoW, demoH,
    demoG, demoOcc, Fin.sum_univ_two]

/-! ### 假设必要性：自相互作用与对称性 / hypothesis necessity: self-interaction and symmetry -/

/-- 【中文】不含 `g_self`、`g_symm` 约束的“原始” HF 能量二次型，用于构造反例。
    [English] A "raw" HF energy quadratic form without the `g_self` and `g_symm`
    constraints, used to build counterexamples. -/
noncomputable def rawHFEnergy {κ : Type*} [Fintype κ]
    (h : κ → ℝ) (g : κ → κ → ℝ) (n : κ → ℝ) : ℝ :=
  (∑ i, n i * h i) + (1 / 2 : ℝ) * ∑ i, ∑ j, n i * n j * g i j

/-- 【中文】不含 `g_self`、`g_symm` 约束的“原始”轨道能量。
    [English] The "raw" orbital energy without the `g_self` and `g_symm` constraints. -/
def rawOrbitalEnergy {κ : Type*} [Fintype κ]
    (h : κ → ℝ) (g : κ → κ → ℝ) (n : κ → ℝ) (k : κ) : ℝ :=
  h k + ∑ j, n j * g k j

/-- 【中文】自相互作用抵消 $g_{kk}=0$ 不可去掉：单轨道模型 $h=1$、$g_{11}=5$ 时，移去
电子的冻结能量差为 $-3.5$，而 $-\varepsilon_1=-6$，Koopmans 恒等式失败。
    [English] Self-interaction cancellation $g_{kk}=0$ cannot be dropped: for the one-orbital
    model $h=1$, $g_{11}=5$, removing the electron gives the frozen energy difference $-3.5$,
    while $-\varepsilon_1=-6$; the Koopmans identity fails. -/
theorem selfInteraction_breaks_koopmans :
    rawHFEnergy (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 5)
        (removeOccupation (fun _ : Fin 1 => (1 : ℝ)) 0)
      - rawHFEnergy (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 5)
          (fun _ : Fin 1 => (1 : ℝ))
      ≠ - rawOrbitalEnergy (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 5)
          (fun _ : Fin 1 => (1 : ℝ)) 0 := by
  norm_num [rawHFEnergy, rawOrbitalEnergy, removeOccupation, occupationChange,
    Fin.sum_univ_one]

/-- 【中文】交换对称性 $g_{ij}=g_{ji}$ 不可去掉：双轨道模型 $h=(0,0)$、
$g_{01}=1$、$g_{10}=2$、$n=(1,1)$ 时，移去轨道 $1$ 电子的冻结能量差为 $-1.5$，
而 $-\varepsilon_1=-2$，Koopmans 恒等式失败。
    [English] Exchange symmetry $g_{ij}=g_{ji}$ cannot be dropped: for the two-orbital model
    $h=(0,0)$, $g_{01}=1$, $g_{10}=2$, $n=(1,1)$, removing the electron from orbital $1$ gives
    the frozen energy difference $-1.5$, while $-\varepsilon_1=-2$; the Koopmans identity
    fails. -/
theorem asymmetric_g_breaks_koopmans :
    rawHFEnergy (fun _ : Fin 2 => (0 : ℝ))
        (fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 2 else 0))
        (removeOccupation (fun _ : Fin 2 => (1 : ℝ)) 1)
      - rawHFEnergy (fun _ : Fin 2 => (0 : ℝ))
          (fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 2 else 0))
          (fun _ : Fin 2 => (1 : ℝ))
      ≠ - rawOrbitalEnergy (fun _ : Fin 2 => (0 : ℝ))
          (fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 2 else 0))
          (fun _ : Fin 2 => (1 : ℝ)) 1 := by
  norm_num [rawHFEnergy, rawOrbitalEnergy, removeOccupation, occupationChange,
    Fin.sum_univ_two]

end Koopmans

/-
  Interface copy — LEFT endpoint / 左侧接口副本

  theory_no : TH-000057 (version 3)
  submission_id : sub_55ad259f78d8666f69d1a8c1
  origin file : Statements.lean
  Declarations are reproduced verbatim from the accepted artifact / 声明名与签名保持原样，未作改动。
-/
/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 冻结轨道电离恒等式：从占据自旋轨道 $k$ 移去一个电子（其余轨道冻结），
     $E^{+}_{frozen}-E_{HF} = -\varepsilon_k$（主定理 `koopmans_ionization`）；
  2. 冻结轨道电子附着恒等式：向虚轨道 $k$ 增加一个电子，
     $E^{-}_{frozen}-E_{HF} = +\varepsilon_k$，故冻结电子亲和势为 $-\varepsilon_k$
     （`koopmans_affinity`、`electronAffinityFrozen_eq`）；
  3. 卡片中的“$\approx$”：精确电离能分解为
     $I_{exact} = -\varepsilon_k + \Delta R + \Delta C$，其中 $\Delta R\le 0$ 是轨道弛豫
     修正、$\Delta C\ge 0$ 是电子相关修正（`exactIonizationEnergy_eq`、
     `koopmansError_eq_relaxation_add_correlation`）；
  4. 两类误差的部分抵消：在 $\Delta R\le 0\le\Delta C$ 且 $|\Delta R|\le\Delta C$ 时，
     Koopmans 误差的绝对值不超过相关能（`koopmansError_abs_le_correlation`）；在严格符号
     $\Delta R<0<\Delta C$ 下，净误差严格小于两类误差绝对值之和
     （`koopmansError_abs_lt_sum`）。

  【English】This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. the frozen-orbital ionization identity: removing one electron from occupied
     spin-orbital $k$ while freezing the other orbitals gives
     $E^{+}_{frozen}-E_{HF} = -\varepsilon_k$ (primary theorem `koopmans_ionization`);
  2. the frozen-orbital electron-attachment identity: adding one electron to a virtual orbital
     $k$ gives $E^{-}_{frozen}-E_{HF} = +\varepsilon_k$, hence the frozen electron affinity is
     $-\varepsilon_k$ (`koopmans_affinity`, `electronAffinityFrozen_eq`);
  3. the card's "$\approx$": the exact ionization energy decomposes as
     $I_{exact} = -\varepsilon_k + \Delta R + \Delta C$, where $\Delta R\le 0$ is the
     orbital-relaxation correction and $\Delta C\ge 0$ is the electron-correlation correction
     (`exactIonizationEnergy_eq`, `koopmansError_eq_relaxation_add_correlation`);
  4. partial cancellation of the two errors: when $\Delta R\le 0\le\Delta C$ and
     $|\Delta R|\le\Delta C$, the absolute Koopmans error is at most the correlation energy
     (`koopmansError_abs_le_correlation`); under strict signs $\Delta R<0<\Delta C$ the net
     error is strictly smaller than the sum of the absolute values of the two errors
     (`koopmansError_abs_lt_sum`).
-/

open scoped BigOperators

namespace Koopmans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】**主定理（Koopmans 电离恒等式，冻结轨道模型）**：设 `W` 是中性闭壳层分子的
HF 积分数据，`n` 是占据数向量（每个自旋轨道占据 $n_i=1$ 或为空 $n_i=0$），`k` 是占据
自旋轨道（$n_k=1$）。把轨道 `k` 的电子移去、其余自旋轨道冻结不变时，
$$E^{+}_{frozen} - E_{HF} = -\varepsilon_k .$$
这正是卡片中 $E^{+}(\mathrm{M})-E_{HF}(\mathrm{M})\approx-\varepsilon_k$ 在冻结轨道
模型内的精确内容；“$\approx$”来自对轨道弛豫与电子相关的忽略，见
`exactIonizationEnergy_eq`。

[English] **Primary theorem (Koopmans ionization identity, frozen-orbital model)**: let `W`
be the HF integral data of a neutral closed-shell molecule, `n` the occupation vector
(each spin-orbital is occupied with $n_i=1$ or virtual with $n_i=0$), and `k` an occupied
spin-orbital ($n_k=1$). Removing the electron from orbital `k` while keeping all other
spin-orbitals frozen at their neutral-molecule forms gives
$$E^{+}_{frozen} - E_{HF} = -\varepsilon_k .$$
This is the exact content of the card's
$E^{+}(\mathrm{M})-E_{HF}(\mathrm{M})\approx-\varepsilon_k$ inside the frozen-orbital model;
the "$\approx$" comes from neglecting orbital relaxation and electron correlation, see
`exactIonizationEnergy_eq`. -/
theorem koopmans_ionization (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (hocc : IsOccupation n) (hk : IsOccupied n k) :
    hfEnergy W (removeOccupation n k) - hfEnergy W n = - orbitalEnergy W n k :=
  hfEnergy_removeOccupation W n k

/-- 【中文】**Koopmans 电子亲和势恒等式（冻结轨道模型）**：设 `k` 是虚自旋轨道
（$n_k=0$）。向轨道 `k` 增加一个电子、其余自旋轨道冻结不变时，
$$E^{-}_{frozen} - E_{HF} = +\varepsilon_k ,$$
故冻结电子亲和势 $E_{HF}-E^{-}_{frozen}=-\varepsilon_k$。这是卡片“用于虚轨道则估计
电子亲和势”的精确冻结轨道内容。

[English] **Koopmans electron-affinity identity (frozen-orbital model)**: let `k` be a
virtual spin-orbital ($n_k=0$). Adding one electron to orbital `k` while keeping all other
spin-orbitals frozen gives
$$E^{-}_{frozen} - E_{HF} = +\varepsilon_k ,$$
so the frozen electron affinity is $E_{HF}-E^{-}_{frozen}=-\varepsilon_k$. This is the exact
frozen-orbital content of the card's statement that the estimate applied to a virtual orbital
gives the electron affinity. -/
theorem koopmans_affinity (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (hocc : IsOccupation n) (hk : IsVirtual n k) :
    hfEnergy W (addOccupation n k) - hfEnergy W n = orbitalEnergy W n k :=
  hfEnergy_addOccupation W n k

/-- 【中文】冻结轨道电离能等于轨道能量的负值：
$E^{+}_{frozen}-E_{HF}=-\varepsilon_k$。

[English] The frozen-orbital ionization energy equals the negative orbital energy:
$E^{+}_{frozen}-E_{HF}=-\varepsilon_k$. -/
theorem ionizationEnergyFrozen_eq (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (hocc : IsOccupation n) (hk : IsOccupied n k) :
    ionizationEnergyFrozen W n k = - orbitalEnergy W n k :=
  koopmans_ionization W n k hocc hk

/-- 【中文】冻结轨道电子亲和势等于轨道能量的负值：
$E_{HF}-E^{-}_{frozen}=-\varepsilon_k$。

[English] The frozen-orbital electron affinity equals the negative orbital energy:
$E_{HF}-E^{-}_{frozen}=-\varepsilon_k$. -/
theorem electronAffinityFrozen_eq (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (hocc : IsOccupation n) (hk : IsVirtual n k) :
    electronAffinityFrozen W n k = - orbitalEnergy W n k := by
  unfold electronAffinityFrozen
  have h := koopmans_affinity W n k hocc hk
  linarith

/-- 【中文】**精确电离能的 Koopmans 误差分解**：精确电离能等于
$$I_{exact} = -\varepsilon_k + \Delta R + \Delta C,$$
其中 $\Delta R=E^{+}_{exact}-E^{+}_{frozen}$ 是轨道弛豫修正，
$\Delta C=E_{HF}-E_{exact}$ 是中性分子的 HF 相关能。该分解把卡片中的“$\approx$”
写成两个被忽略误差的精确和。

[English] **Koopmans error decomposition of the exact ionization energy**: the exact
ionization energy equals
$$I_{exact} = -\varepsilon_k + \Delta R + \Delta C,$$
where $\Delta R=E^{+}_{exact}-E^{+}_{frozen}$ is the orbital-relaxation correction and
$\Delta C=E_{HF}-E_{exact}$ is the neutral-molecule HF correlation energy. The decomposition
writes the card's "$\approx$" as the exact sum of the two neglected errors. -/
theorem exactIonizationEnergy_eq (B : KoopmansBenchmark ι) (k : ι)
    (hk : IsOccupied B.n k) :
    B.exactIonizationEnergy = - orbitalEnergy B.W B.n k
      + B.relaxationCorrection k + B.correlationCorrection := by
  have h := hfEnergy_removeOccupation B.W B.n k
  unfold KoopmansBenchmark.exactIonizationEnergy KoopmansBenchmark.relaxationCorrection
    KoopmansBenchmark.correlationCorrection
  linarith

/-- 【中文】Koopmans 误差 $\eta_k = I_{exact}-(-\varepsilon_k)$ 等于两类修正之和：
$$\eta_k = \Delta R + \Delta C.$$

[English] The Koopmans error $\eta_k = I_{exact}-(-\varepsilon_k)$ equals the sum of the two
corrections:
$$\eta_k = \Delta R + \Delta C.$$ -/
theorem koopmansError_eq_relaxation_add_correlation (B : KoopmansBenchmark ι) (k : ι) :
    B.koopmansError k = B.relaxationCorrection k + B.correlationCorrection := by
  have h := hfEnergy_removeOccupation B.W B.n k
  unfold KoopmansBenchmark.koopmansError KoopmansBenchmark.exactIonizationEnergy
    KoopmansBenchmark.relaxationCorrection KoopmansBenchmark.correlationCorrection
  linarith

/-- 【中文】**部分抵消的定量界**：若轨道弛豫使离子能量下降（$\Delta R\le0$）、
HF 相关能为非负（$\Delta C\ge0$），且弛豫幅度不超过相关能
（$-\Delta C\le\Delta R$），则 Koopmans 误差的绝对值不超过相关能：
$$|\eta_k| \le \Delta C .$$

[English] **Quantitative partial-cancellation bound**: if orbital relaxation lowers the ion
energy ($\Delta R\le0$), the HF correlation energy is nonnegative ($\Delta C\ge0$), and the
relaxation magnitude does not exceed the correlation energy ($-\Delta C\le\Delta R$), then the
absolute Koopmans error is at most the correlation energy:
$$|\eta_k| \le \Delta C .$$ -/
theorem koopmansError_abs_le_correlation (B : KoopmansBenchmark ι) (k : ι)
    (hrelax : B.relaxationCorrection k ≤ 0)
    (hcorr : 0 ≤ B.correlationCorrection)
    (hbound : - B.correlationCorrection ≤ B.relaxationCorrection k) :
    |B.koopmansError k| ≤ B.correlationCorrection := by
  rw [koopmansError_eq_relaxation_add_correlation B k]
  have hnonneg : 0 ≤ B.relaxationCorrection k + B.correlationCorrection := by linarith
  rw [abs_of_nonneg hnonneg]
  linarith

/-- 【中文】**部分抵消的严格形式**：若 $\Delta R<0<\Delta C$（两类误差符号相反且均非零），
则净 Koopmans 误差严格小于两类误差绝对值之和：
$$|\eta_k| < |\Delta R| + \Delta C .$$
这可解读为卡片所说“两类误差部分抵消”：若只保留其中一个误差，偏差会更大。

[English] **Strict form of partial cancellation**: if $\Delta R<0<\Delta C$ (the two errors
have opposite signs and are both nonzero), then the net Koopmans error is strictly smaller
than the sum of the absolute values of the two errors:
$$|\eta_k| < |\Delta R| + \Delta C .$$
This is the sense in which the card's "the two errors partly cancel": keeping only one of
the two errors would give a larger deviation. -/
theorem koopmansError_abs_lt_sum (B : KoopmansBenchmark ι) (k : ι)
    (hrelax : B.relaxationCorrection k < 0)
    (hcorr : 0 < B.correlationCorrection) :
    |B.koopmansError k| < |B.relaxationCorrection k| + B.correlationCorrection := by
  rw [koopmansError_eq_relaxation_add_correlation B k, abs_of_neg hrelax]
  rw [abs_lt]
  constructor <;> linarith

end Koopmans
