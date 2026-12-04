/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): Within Hartree–Fock theory, the energy required to remove an
  electron from occupied spin-orbital k of a closed-shell molecule, keeping all remaining
  spin-orbitals frozen at their neutral-molecule forms, is the negative of the orbital energy:
  $E^{+}(\mathrm{M}) - E_{HF}(\mathrm{M}) \approx -\varepsilon_{k}$. Because orbital
  relaxation (reorganization of the ion) and electron correlation are both neglected, the
  estimate is approximate, with the two errors partly cancelling; applied to a virtual orbital
  it estimates the electron affinity.

  理论卡（statement_zh）：在 Hartree–Fock 理论框架内，从闭壳层分子的占据自旋轨道 k 移去
  一个电子（其余自旋轨道保持中性分子形式冻结不变）所需能量近似等于该轨道能量的负值：
  $E^{+}(\mathrm{M}) - E_{HF}(\mathrm{M}) \approx -\varepsilon_{k}$。由于忽略了轨道弛豫
  （离子重组）与电子相关，该估计为近似，且两类误差部分抵消；用于虚轨道则估计电子亲和势。

  Module layout / 模块布局：
  * `Definitions` — `OrbitalIntegrals`（核心哈密顿量对角元 $h_{ii}$、库仑减交换积分
    $g_{ij}=J_{ij}-K_{ij}$、对称性 `g_symm`、自相互作用抵消 `g_self`）、占据数谓词
    `IsOccupation`/`IsOccupied`/`IsVirtual`、HF 能量二次型 `hfEnergy`、Fock 轨道能量
    `orbitalEnergy`、占据改变 `occupationChange`/`removeOccupation`/`addOccupation`、
    冻结电离能/电子亲和势，以及误差分解基准 `KoopmansBenchmark` 与三个修正量。
  * `Proofs.Core` — 核心代数：$E_{HF}(n+c\delta_k)-E_{HF}(n)=c\,\varepsilon_k$，
    由二次型展开、$g_{ij}=g_{ji}$ 与 $g_{kk}=0$ 得到；$c=\mp1$ 给出电离/附着恒等式。
  * `Proofs.Checks` — 具体数值见证与假设必要性反例（$g_{kk}\ne0$、$g_{ij}\ne g_{ji}$）。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 公开陈述层：主定理 `koopmans_ionization`、虚轨道电子亲和势
    `koopmans_affinity`，以及精确电离能的误差分解与部分抵消界。

  Scope notes / 范围说明：
  * 卡片中的 “$\approx$” 在冻结轨道模型内被形式化为精确等式
    `koopmans_ionization`；离开冻结轨道模型后，精确电离能的偏差由
    `exactIonizationEnergy_eq` 精确分解为轨道弛豫修正与电子相关修正。
  * 卡片未逐字写出的积分性质（$g_{ij}=g_{ji}$、$g_{kk}=0$，即 $J_{kk}=K_{kk}$）作为
    `OrbitalIntegrals` 的显式字段给出；相关误差的符号条件（$\Delta R\le0$、
    $\Delta C\ge0$）作为 `koopmansError_abs_le_correlation` 与
    `koopmansError_abs_lt_sum` 的显式假设给出，并逐项记入 report 的 `premise_gaps`。
  * 本工件不形式化闭壳层空间轨道的配对结构，也不形式化精确多体变分问题；这些属于
    冻结轨道模型的建模约定与卡片“部分抵消”的物理背景。

  【English】Scope notes:
  * The card's "$\approx$" is formalized inside the frozen-orbital model as the exact
    identity `koopmans_ionization`; outside that model, the deviation of the exact ionization
    energy is decomposed exactly into an orbital-relaxation correction and an
    electron-correlation correction by `exactIonizationEnergy_eq`.
  * The integral properties not written literally in the card ($g_{ij}=g_{ji}$ and
    $g_{kk}=0$, i.e. $J_{kk}=K_{kk}$) are explicit fields of `OrbitalIntegrals`; the signs of
    the two corrections ($\Delta R\le0$, $\Delta C\ge0$) are explicit hypotheses of
    `koopmansError_abs_le_correlation` and `koopmansError_abs_lt_sum`, and are itemized in the
    report's `premise_gaps`.
  * This artifact does not formalize the spatial-orbital pairing structure of a closed shell,
    nor the exact many-body variational problem; these are modeling conventions of the
    frozen-orbital model and the physical background of the card's "partial cancellation".
-/
import Statements
