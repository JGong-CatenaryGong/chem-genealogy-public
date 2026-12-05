/-
  Theory TH-000055 — HMO（Hückel 分子轨道理论 / Hückel Molecular-Orbital Theory）
  Theory.lean — 形式化工件的根模块 / root module of the formalization artifact.

  理论卡（statement_zh）：对平面共轭烃的 π 电子，Hückel 理论在以下近似下求解 LCAO 久期方程：
  $H_{ii}=\alpha$（库仑积分），成键原子对 $H_{ij}=\beta$、其余为 0（共振积分），
  $S_{ij}=\delta_{ij}$（零重叠）。π 能量由 $\det(H_{ij}-E\delta_{ij})=0$ 求得；如三碳链
  （矩阵元 $\alpha-E$ 与 $\beta$）给出
  $E=\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$。π 总能量为占据轨道能量之和，
  离域能相对于定域乙烯型 π 键计量。

  Theory Card (statement_en): For the π electrons of a planar conjugated hydrocarbon, Hückel theory
  solves the LCAO secular equations with the approximations $H_{ii}=\alpha$ (Coulomb integral),
  $H_{ij}=\beta$ for bonded atom pairs and 0 otherwise (resonance integral), and
  $S_{ij}=\delta_{ij}$ (zero overlap). The π energies follow from
  $\det(H_{ij}-E\delta_{ij})=0$; e.g. for a three-carbon chain the determinant with entries
  α−E and β gives $E=\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$. The total π energy is the
  sum over occupied orbitals, and the delocalization energy is measured relative to localized
  ethylene-like π bonds.

  模块布局 / Module layout：
  * `Definitions` — `HückelParameters`、`hückelMatrix`、`IsHückelAdjacency`、`overlapMatrix`、
    `secularMatrix`、`secularDet`、`SecularEquation`、`chain3Adjacency`/`chain2Adjacency`、
    `Eplus`/`Ezero`/`Eminus`、LCAO 系数、占据数与总能量、离域能、键级、离散谱阶梯。
  * `Proofs.Core` — 一般 Hückel 矩阵引理（矩阵元分解、对称性、特征向量提升）、三碳链久期
    行列式与根刻画、LCAO 本征方程、总能量/Aufbau/离域能/键级、kernel `SpectralModel` 实例化、
    主定理 `chain3_hückel_summary`。
  * `Proofs.Checks` — 具体见证 $\alpha=0,\beta=-1$ 的非平凡性检查（根与非根并存、离域能为正、
    键级严格位于 $(0,1)$）。
  * `Statements` — 卡片各条款对应的公开定理接口（`card_*`）。
  * `Theory` — 根模块，仅 import `Statements`。

  范围与前提 / Scope and premises：
  * 卡片明确说明 $\beta$ 是共振积分，但未固定其符号。π 总能量的占据指定（两个电子在
    $E_+$、一个在 $E_0$）以及“离域能为正”对应物理上的成键约定 $\beta<0$；本工件把它们写成
    显式定理假设 `hβ : P.beta < 0`，并在 `report.json.premise_gaps` 中记录。
  * 卡片把“π 总能量为占据轨道能量之和”作为模型陈述，但未给出占据数；本工件以显式定义
    `occupationAllyl` 指定烯丙基自由基的占据，并用 `IsAufbau` 检查其与能量次序相容。
  * “相对于定域乙烯型 π 键计量”未给出参考态细节；本工件把参考态显式定义为
    `allylLocalizedReference`（一个乙烯型 π 键加一个未成键 $2p$ 电子）。
  * 本工件只形式化三碳链/乙烯骨架与一般矩阵结构引理，不声称所有平面共轭烃的谱、也不涉及
    Hückel $4n+2$ 芳香性规则的计数结论。
-/
import Statements
