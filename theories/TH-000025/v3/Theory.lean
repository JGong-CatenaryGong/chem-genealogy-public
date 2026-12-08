/-
  Theory TH-000025 — Einstein A/B Coefficient Detailed-Balance Relation
  Root module.

  The theory card states a single Einstein-coefficient identity.  For two
  levels with degeneracies `g1`, `g2` and Einstein coefficients `B12`
  (absorption) and `B21` (stimulated emission), the card defines the absorption
  coefficient as `(g2 / g1) * B21`; this coefficient equals `B12` if and only if
  `g1 * B12 = g2 * B21`, the degeneracy-weighted detailed-balance relation.

  The artifact is organized as follows.

  * `Definitions.lean` introduces `detailedBalance`, the card's
    `absorptionCoefficient`, the intrinsic per-sublevel coefficients, the two
    unit conventions (built on the shared kernel type
    `ChemLean.Kernel.QuantityConvention`) and the bundled interface
    `TwoLevelEinstein`, whose degeneracy positivity follows the shared kernel
    convention `ChemLean.Kernel.DiscreteEnsemble.degeneracy_pos`.
  * `Proofs.lean` proves the algebraic rearrangements of the identity (ratio
    form, per-sublevel form, reduced-coefficient form, common rescaling) and the
    two directions of the biconditional.
  * `Statements.lean` states the card's biconditional
    (`absorptionCoefficient_eq_iff`), its ratio form, the bundled and
    kernel-instantiated versions, and concrete non-triviality witnesses.
  * `Theory.lean` (this file) imports the three modules as the entry point.

  Fidelity to the card.  The formalization proves exactly the stated
  Einstein-coefficient identity.  It does not identify one absorbed photon with
  one reacted molecule, does not introduce a photochemical quantum yield, does
  not constrain the spontaneous-emission coefficient `A21`, and does not assume
  a kinetic mechanism or an equilibrium radiation field.  Those conversions
  require additional kinetic assumptions, as the card itself states.

  The only side condition is `g1 ≠ 0`, needed because `g1` occurs in the
  denominator of the card's displayed coefficient; for a physical level the
  degeneracy is a positive multiplicity, which is recorded as an explicit
  hypothesis and as the positivity fields of `TwoLevelEinstein`.

  理论卡 TH-000025 —— Einstein 系数细平衡关系，根模块。

  理论卡陈述单个 Einstein 系数恒等式。对简并度 `g1`、`g2` 与 Einstein 系数
  `B12`（吸收）、`B21`（受激发射），卡片把吸收系数定义为 `(g2 / g1) * B21`；
  该系数等于 `B12` 当且仅当 `g1 * B12 = g2 * B21`，即带简并度权重的细致平衡
  关系。

  工件组织如下。

  * `Definitions.lean` 引入 `detailedBalance`、卡片的 `absorptionCoefficient`、
    内禀逐子能级系数、两个单位约定（建立在共享 kernel 类型
    `ChemLean.Kernel.QuantityConvention` 上）以及打包接口 `TwoLevelEinstein`；
    其简并度正性沿用共享 kernel 约定
    `ChemLean.Kernel.DiscreteEnsemble.degeneracy_pos`。
  * `Proofs.lean` 证明该恒等式的代数改写（比值形式、逐子能级形式、约化系数形式、
    共同缩放）以及双条件句的两个方向。
  * `Statements.lean` 陈述卡片双条件句（`absorptionCoefficient_eq_iff`）、其比值
    形式、打包与 kernel 实例化版本，以及具体非平凡性见证。
  * `Theory.lean`（本文件）导入三个模块作为入口。

  对卡片的忠实性。本工件只证明所陈述的 Einstein 系数恒等式。它不把每个吸收光子
  等同于一个反应分子，不引入光化学量子产率，不约束自发辐射系数 `A21`，也不假设
  动力学机制或平衡辐射场。这些转换需要额外的动力学假设，正如卡片本身所述。

  唯一的附加条件是 `g1 ≠ 0`，因为 `g1` 出现在卡片所示系数的分母中；对物理能级，
  简并度是正的多重度，这被记录为显式假设以及 `TwoLevelEinstein` 的正性字段。
-/
import Definitions
import Proofs
import Statements
