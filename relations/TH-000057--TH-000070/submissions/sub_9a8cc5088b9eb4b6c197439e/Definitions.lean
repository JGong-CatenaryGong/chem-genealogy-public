/-
  ChemLean relation task — bridge premises and symbol mappings.

  LEFT  endpoint: TH-000057 v3, Koopmans' theorem (frozen-orbital Hartree–Fock
                  estimate, `sub_55ad259f78d8666f69d1a8c1`).
  RIGHT endpoint: TH-000070 v3, cubic correlation-energy basis-set extrapolation
                  (`sub_aac0360bb00b1d4ef427b7ef`).

  【中文】两侧接口没有共同的原始符号：左端是自旋轨道占据数上的 Hatree–Fock
  二次型（轨道能量 $\varepsilon_k$、冻结轨道能量差），右端是相关一致基组序列上
  相关能的三次反幂外推（基数 $n$、权重 $n^3$）。唯一能把两侧接起来的对象是
  **中性分子的电子相关修正**：
  * 左端 `Koopmans.KoopmansBenchmark.correlationCorrection` 把它定义为
    $\Delta C=E_{HF}-E_{exact}$（HF 能量高出精确能量的部分，符号为正）；
  * 右端 `CORRCBS.IsCubicTwoPointModel` 约束的是基组相关能 $E_n^{corr}$ 随基数
    $n$ 的三次反幂行为（通常记为 $E_{exact}-E_{HF}$，符号与 $\Delta C$ 相反）。
  本文件把这条符号映射和建立在其上的桥前提写成显式定义；桥前提本身不隐藏在任何
  结构或类型类中，而是 `CBSCorrelationBridge` 这一 `Prop`，并在主定理中作为显式
  假设传入。

  【English】The two interfaces share no primitive symbol: the left one is a
  Hartree–Fock quadratic form in spin-orbital occupations (orbital energy
  $\varepsilon_k$, frozen-orbital energy differences), the right one is a
  cubic inverse-power extrapolation of correlation energies along a
  correlation-consistent basis hierarchy (cardinal number $n$, weights $n^3$).
  The only object that connects them is the **electron-correlation correction of
  the neutral molecule**:
  * on the left, `Koopmans.KoopmansBenchmark.correlationCorrection` defines it as
    $\Delta C=E_{HF}-E_{exact}$ (the amount by which the HF energy exceeds the
    exact energy; positive by convention);
  * on the right, `CORRCBS.IsCubicTwoPointModel` constrains the basis-set
    correlation energy $E_n^{corr}$ as an inverse-cubic function of the cardinal
    number $n$ (usually written $E_{exact}-E_{HF}$, i.e. with the opposite
    sign to $\Delta C$).
  This file records that symbol mapping and the bridge premise built on it.  The
  bridge premise is not hidden in any structure or typeclass: it is the `Prop`
  `CBSCorrelationBridge`, passed as an explicit hypothesis to the main theorem.
-/
import ChemLean.Kernel.Units
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open Koopmans CORRCBS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Symbol mapping / 符号映射 -/

/-- 【中文】左端 → 右端的符号映射：左端的相关修正 $\Delta C=E_{HF}-E_{exact}$
就是右端基组相关能 $E^{corr}=E_{exact}-E_{HF}$ 的相反数。映射只翻转符号，不改变
能量单位与绝对值。

[English] Left → right symbol mapping: the left correlation correction
$\Delta C=E_{HF}-E_{exact}$ is the negative of the right basis-set correlation
energy $E^{corr}=E_{exact}-E_{HF}$. The mapping only flips the sign; it changes
neither the energy unit nor the magnitude. -/
def correctionToCorrelationEnergy (ΔC : ℝ) : ℝ := -ΔC

/-- 【中文】右端 → 左端的符号映射（逆映射）：$E^{corr}\mapsto\Delta C=-E^{corr}$。

[English] Right → left symbol mapping (the inverse): $E^{corr}\mapsto\Delta C=-E^{corr}$. -/
def correlationEnergyToCorrection (Ecorr : ℝ) : ℝ := -Ecorr

/-- 【中文】基数权重映射：右端的基数立方权重 `CORRCBS.cardinalCube` 是两侧共享的
唯一无量纲权重；左端没有对应量（占据数是无量纲计数，但不是基数）。

[English] Cardinal-weight mapping: the right cardinal cube `CORRCBS.cardinalCube`
is the only dimensionless weight the relation uses; the left side has no
counterpart (occupation numbers are dimensionless counts, but they are not
cardinal numbers). -/
def cardinalWeight (n : ℕ) : ℝ := CORRCBS.cardinalCube n

/-! ### Bridge premise / 桥前提 -/

/-- 【中文】**桥前提 BP1（相关能识别）**：存在一个相关能序列 `c`，它在相邻基数
`n`、`n-1` 处满足右端的三次反幂两点模型，其公共极限恰是左端基准
`B` 的相关修正 $\Delta C$，公共振幅为 `A`。

这条 `Prop` 同时承担两件事：
1. `c j` 是第 `j` 号基组下中性分子的相关修正（左端 `correlationCorrection` 的
   基组实例）——这是左右接口之间的语义识别，Lean 中只能作为显式假设保留；
2. $\Delta C$ 是该序列的完全基组极限——即右端模型的公共极限。

它不声称 `c` 的具体数值，也不声称任意基组都服从三次反幂律。

[English] **Bridge premise BP1 (correlation-energy identification)**: there is a
correlation-energy sequence `c` that satisfies the right inverse-cubic two-point
model at the successive cardinals `n` and `n-1`, whose common limit is exactly
the left benchmark `B`'s correlation correction $\Delta C$, with common
amplitude `A`.

The `Prop` carries two things at once:
1. `c j` is the neutral-molecule correlation correction in basis cardinal `j`
   (a basis-set instance of the left `correlationCorrection`) — a semantic
   identification between the two interfaces that can only be kept as an
   explicit hypothesis in Lean;
2. $\Delta C$ is the complete-basis-set limit of that sequence — the common
   limit of the right model.

It asserts neither numerical values for `c` nor that arbitrary basis sets obey
the inverse-cubic law. -/
def CBSCorrelationBridge (B : Koopmans.KoopmansBenchmark ι) (c : ℕ → ℝ)
    (A : ℝ) (n : ℕ) : Prop :=
  CORRCBS.IsCubicTwoPointModel c B.correlationCorrection A n

/-! ### Composite objects / 组合对象 -/

/-- 【中文】左端能确定的部分：冻结轨道估计 $-\varepsilon_k$ 加上离子侧修正
$\Delta R$。由 `Koopmans.exactIonizationEnergy_eq`，精确电离能等于这一部分加上
相关修正 $\Delta C$；因此左端把电离能确定到“差一个 $\Delta C$”。

[English] The part the left interface determines: the frozen-orbital estimate
$-\varepsilon_k$ plus the ion-side correction $\Delta R$. By
`Koopmans.exactIonizationEnergy_eq` the exact ionization energy equals this part
plus the correlation correction $\Delta C$, so the left interface fixes the
ionization energy "up to $\Delta C$". -/
noncomputable def frozenPlusRelaxation (B : Koopmans.KoopmansBenchmark ι) (k : ι) : ℝ :=
  - Koopmans.orbitalEnergy B.W B.n k + B.relaxationCorrection k

/-- 【中文】组合相关修正：把右端的两点三次反幂外推公式作用到相邻基数的两个相关修正
上，得到完全基组极限的估计 $\widehat{\Delta C}_\infty$。

[English] Composite correlation correction: the right two-point inverse-cubic
extrapolation applied to the two successive cardinal correlation corrections,
i.e. an estimate $\widehat{\Delta C}_\infty$ of the complete-basis-set limit. -/
noncomputable def compositeCorrelationCorrection (n : ℕ) (cn cm : ℝ) : ℝ :=
  CORRCBS.cubicExtrapolate n cn cm

/-- 【中文】组合电离能预测：左端的 $-\varepsilon_k+\Delta R$ 加上右端外推得到的
$\widehat{\Delta C}_\infty$。

[English] Composite ionization-energy prediction: the left-hand
$-\varepsilon_k+\Delta R$ plus the right-hand extrapolated
$\widehat{\Delta C}_\infty$. -/
noncomputable def compositeIonizationEnergy (B : Koopmans.KoopmansBenchmark ι) (k : ι)
    (n : ℕ) (cn cm : ℝ) : ℝ :=
  frozenPlusRelaxation B k + compositeCorrelationCorrection n cn cm

/-- 【中文】组合 Koopmans 误差预测：$\Delta R+\widehat{\Delta C}_\infty$，
即把左端的误差分解 $\eta_k=\Delta R+\Delta C$ 中的 $\Delta C$ 换成右端外推值。

[English] Composite Koopmans-error prediction: $\Delta R+\widehat{\Delta C}_\infty$,
i.e. the left error decomposition $\eta_k=\Delta R+\Delta C$ with $\Delta C$
replaced by the right extrapolated value. -/
noncomputable def compositeKoopmansError (B : Koopmans.KoopmansBenchmark ι) (k : ι)
    (n : ℕ) (cn cm : ℝ) : ℝ :=
  B.relaxationCorrection k + compositeCorrelationCorrection n cn cm

end ChemRelation
