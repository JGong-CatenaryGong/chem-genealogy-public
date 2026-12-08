/-
  TH-000151 — Pólya–Burnside Orbit Counting and Chemical Isomer Enumeration
  Root module.

  The theory card states three things.

  1.  For a finite group `G` acting on a finite set `X`, the number of orbits is
      `|X/G| = |G|⁻¹ ∑_{g∈G} |Fix_X(g)|`, where `Fix_X(g) = {x ∈ X : g • x = x}`.
  2.  If `G` acts on `n` sites and `c_j(g)` is the number of cycles of length `j`
      in `g`, the cycle index is
      `Z_G(t₁,…,tₙ) = |G|⁻¹ ∑_{g∈G} ∏_{j=1}^{n} t_j^{c_j(g)}`.
  3.  If every site independently receives one of `m` colours or substituent
      types, setting every `t_j = m` gives the number of inequivalent
      configurations.

  The card also delimits the scope: the formula presupposes a fixed finite group
  action, it does not distinguish enantiomers beyond the chosen action, and
  changing the group or the site set changes the enumeration.  These scope
  conditions are made explicit in the formalization by keeping the group
  `G`, the site set `X` and the action `MulAction G X` as parameters, and by
  recording the modelling gap in `report.json`.

  Organization of the artifact.

  * `Definitions.lean` — the induced action on colourings, the orbit and
    fixed-point counts, the cycle number and cycle-length statistics `c_j(g)`,
    the cycle index `Z_G` and its diagonal evaluation `Z_G(m,…,m)`, and the
    bundled `EnumerationData` record reusing the shared kernel interface
    `ChemLean.Kernel.SymmetryAction`.
  * `Proofs.lean` — invariance of fixed colourings on cycles, the bijection
    between fixed colourings and functions on cycles, the fixed-point count
    `|C|^{#cycles(g)}`, the additivity `∑_j c_j(g) = #cycles(g)`, the diagonal
    product evaluation, and Burnside's lemma for colourings.
  * `Statements.lean` — the card's orbit-count formula in division-free and
    rational form, the cycle-index evaluation theorem, the Pólya–Burnside
    enumeration theorem `cycleIndex_counts_colourings` (the primary
    declaration), its `Fin m` specialisation, the bundled-interface unpacking
    theorem, and the non-vacuity checks `Z_G(1) = 1`, `Z_G(0) = 0`,
    one colour giving one class, and no colour giving no class.

  Fidelity.  The only imported external facts are Mathlib's Burnside lemma
  `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group` and the standard
  finite-type cardinality lemmas; the cycle-index refinement, the
  cycle-to-colouring substitution, and the enumeration theorems are proved
  here.  No placeholder proof, no project-defined assumption, no native
  evaluation and no low-level unsafe declaration occurs; the audit
  `Audit.lean` confirms that every public theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound`.

  理论卡 TH-000151 —— Pólya–Burnside 轨道计数与化学异构枚举，根模块。

  理论卡陈述三件事。

  1.  有限群 `G` 作用于有限集合 `X` 时，轨道数为
      `|X/G| = |G|⁻¹ ∑_{g∈G} |Fix_X(g)|`，其中 `Fix_X(g) = {x ∈ X : g • x = x}`。
  2.  若 `G` 作用于 `n` 个位点、`c_j(g)` 为 `g` 中长度为 `j` 的循环数，则循环指标为
      `Z_G(t₁,…,tₙ) = |G|⁻¹ ∑_{g∈G} ∏_{j=1}^{n} t_j^{c_j(g)}`。
  3.  若每个位点独立地取 `m` 种颜色或取代基类型之一，令所有 `t_j = m` 即得不等价
      构型数。

  理论卡同时界定了适用范围：公式预设固定的有限群作用，除所选作用外不区分对映体，
  更换群或位点集会改变枚举结果。本形式化把这些范围条件显式化：群 `G`、位点集 `X`
  与作用 `MulAction G X` 始终作为参数，建模缺口记录于 `report.json`。

  工件组织如下。

  * `Definitions.lean` —— 着色上的诱导作用、轨道数与不动点数、循环数与循环长度统计
    `c_j(g)`、循环指标 `Z_G` 及其对角取值 `Z_G(m,…,m)`，以及复用共享 kernel 接口
    `ChemLean.Kernel.SymmetryAction` 的打包记录 `EnumerationData`。
  * `Proofs.lean` —— 不动着色在循环上的不变性、不动着色与“循环上的函数”之间的双射、
    不动点数 `|C|^{#cycles(g)}`、可加性 `∑_j c_j(g) = #cycles(g)`、对角乘积求值，
    以及着色的 Burnside 引理。
  * `Statements.lean` —— 卡片的轨道计数公式（无除法形式与有理数形式）、循环指标求值
    定理、Pólya–Burnside 枚举定理 `cycleIndex_counts_colourings`（主声明）、其
    `Fin m` 特化、打包接口解包定理，以及非空性检查 `Z_G(1) = 1`、`Z_G(0) = 0`、
    单色给出唯一构型类、无色给出零构型类。

  忠实性。外部仅引用 Mathlib 的 Burnside 引理
  `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group` 与标准有限基数引理；
  循环指标细化、循环到着色的代换与枚举定理均在此证明。工件不含占位证明、不含项目
  自定义假设、不含本机求值、不含底层不安全声明；审计 `Audit.lean` 确认所有公开定理
  只依赖 `propext`、`Classical.choice` 与 `Quot.sound`。
-/
import Definitions
import Proofs
import Statements
