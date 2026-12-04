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
import Proofs
import Mathlib.Tactic.Linarith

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
