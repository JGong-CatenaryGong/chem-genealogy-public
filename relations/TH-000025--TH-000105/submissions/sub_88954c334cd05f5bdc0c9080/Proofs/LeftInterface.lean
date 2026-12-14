import ChemLean.Kernel.StatMech
import ChemLean.Kernel.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Interface copy of left theory TH-000025 (version 3, submission sub_fdd11855e9da51582acc5542).
Declarations and signatures are unchanged.
-/
/-
  Theory TH-000025 — Einstein A/B Coefficient Detailed-Balance Relation
  Definitions module.

  This module introduces exactly the objects named by the theory card and
  nothing else:

  * `detailedBalance g1 g2 B12 B21` is the degeneracy-weighted Einstein
    detailed-balance relation `g1 * B12 = g2 * B21` between the absorption
    coefficient `B12` and the stimulated-emission coefficient `B21`.
  * `absorptionCoefficient g1 g2 B21` is the auxiliary absorption coefficient
    that the card defines as `(g2 / g1) * B21`.
  * `perSublevelAbsorption` / `perSublevelEmission` are the two ratios
    `B12 / g2` and `B21 / g1`; their equality is an equivalent rewriting of the
    detailed-balance relation (each individual degenerate sublevel pair then
    carries the same coefficient).
  * `TwoLevelEinstein` bundles two levels with positive degeneracies and the two
    B coefficients.  The positivity fields follow the shared-kernel convention
    `ChemLean.Kernel.DiscreteEnsemble.degeneracy_pos`; they are ordinary
    structure fields with projections and are discharged explicitly wherever
    they are used.
  * `einsteinBConvention` and `degeneracyConvention` record the unit / reference
    conventions of the (dimensionful) B coefficients and of the dimensionless
    degeneracies, using the shared kernel type `ChemLean.Kernel.QuantityConvention`.

  The card's statement is purely an identity between Einstein coefficients.
  No photochemical quantum yield, no kinetic model, no spontaneous-emission
  coefficient `A21` and no equilibrium radiation field are introduced here.

  理论卡 TH-000025 —— Einstein 系数细平衡关系，定义模块。

  本模块只引入理论卡明确命名的对象：

  * `detailedBalance g1 g2 B12 B21` 是带简并度权重的 Einstein 细平衡关系
    `g1 * B12 = g2 * B21`，联系吸收系数 `B12` 与受激发射系数 `B21`。
  * `absorptionCoefficient g1 g2 B21` 是卡片定义的辅助吸收系数 `(g2 / g1) * B21`。
  * `perSublevelAbsorption` / `perSublevelEmission` 分别是 `B12 / g2` 与
    `B21 / g1`；二者相等是细平衡关系的等价改写（此时每一对简并子能级携带
    同一个系数）。
  * `TwoLevelEinstein` 打包两个能级的正简并度与两个 B 系数。正性字段沿用共享
    kernel 约定 `ChemLean.Kernel.DiscreteEnsemble.degeneracy_pos`；它们是普通
    结构字段，自带投影，并在使用处被显式解包。
  * `einsteinBConvention` 与 `degeneracyConvention` 用共享 kernel 类型
    `ChemLean.Kernel.QuantityConvention` 记录（有量纲的）B 系数与（无量纲的）
    简并度的单位 / 参考约定。

  卡片陈述只是 Einstein 系数之间的恒等式。本模块不引入光化学量子产率、动力学
  模型、自发辐射系数 `A21` 或平衡辐射场。
-/

namespace Einstein

open ChemLean.Kernel

/-! ## The detailed-balance relation and the card's absorption coefficient -/

/-- Degeneracy-weighted Einstein detailed balance between two levels:
    `g1 * B12 = g2 * B21`, where `g1`, `g2` are the level degeneracies and
    `B12` (absorption) and `B21` (stimulated emission) are the Einstein
    B coefficients.

    带简并度权重的 Einstein 细平衡关系：`g1 * B12 = g2 * B21`，其中 `g1`、`g2`
    为能级简并度，`B12`（吸收）与 `B21`（受激发射）为 Einstein B 系数。 -/
def detailedBalance (g1 g2 B12 B21 : ℝ) : Prop :=
  g1 * B12 = g2 * B21

/-- The absorption coefficient as the theory card defines it in terms of the
    stimulated-emission coefficient and the two degeneracies:
    `(g2 / g1) * B21`.

    理论卡用受激发射系数与两个简并度定义的吸收系数：`(g2 / g1) * B21`。 -/
noncomputable def absorptionCoefficient (g1 g2 B21 : ℝ) : ℝ :=
  (g2 / g1) * B21

/-- Intrinsic absorption coefficient per upper sublevel, `B12 / g2`.
    Equality with `perSublevelEmission` is equivalent to detailed balance.

    每个上子能级的内禀吸收系数 `B12 / g2`。它与 `perSublevelEmission` 相等
    当且仅当细平衡成立。 -/
noncomputable def perSublevelAbsorption (g2 B12 : ℝ) : ℝ :=
  B12 / g2

/-- Intrinsic stimulated-emission coefficient per lower sublevel, `B21 / g1`.

    每个下子能级的内禀受激发射系数 `B21 / g1`。 -/
noncomputable def perSublevelEmission (g1 B21 : ℝ) : ℝ :=
  B21 / g1

/-! ## Unit and reference-state conventions -/

/-- Unit convention of the Einstein B coefficients, recorded with the shared
    kernel type `ChemLean.Kernel.QuantityConvention`.

    For a radiation field described by the spectral energy density `ρ(ν)` per
    ordinary frequency `ν` (Hz), the transition rate per atom is `B * ρ(ν)`, so
    `B` carries units `m^3 J^-1 s^-2`.  If the field is instead described per
    angular frequency `ω`, the numerical value of `B` differs by `2π`.  The
    card's relation is an identity between the two coefficients in one and the
    same convention, so no numerical unit conversion is asserted here.

    Einstein B 系数的单位约定，用共享 kernel 类型
    `ChemLean.Kernel.QuantityConvention` 记录。

    若辐射场以普通频率 `ν`（Hz）的谱能量密度 `ρ(ν)` 描述，则每个原子的跃迁
    速率为 `B * ρ(ν)`，故 `B` 的单位为 `m^3 J^-1 s^-2`。若改以角频率 `ω` 描述，
    `B` 的数值相差 `2π`。卡片关系是同一约定下两个系数之间的恒等式，因此本工件
    不声称任何数值单位换算。 -/
def einsteinBConvention : QuantityConvention where
  symbol := "B12, B21"
  unit := "m^3 J^-1 s^-2 for spectral energy density per frequency nu"
  reference := "both coefficients in one and the same radiation-field convention; no equilibrium state used"

/-- Convention for the level degeneracies: positive dimensionless
    multiplicities (`g_i >= 1` for a physical level), matching the shared kernel
    field `ChemLean.Kernel.DiscreteEnsemble.degeneracy_pos` (`0 < g_i`).

    能级简并度的约定：正的无量纲多重度（物理能级 `g_i >= 1`），与共享 kernel
    字段 `ChemLean.Kernel.DiscreteEnsemble.degeneracy_pos`（`0 < g_i`）一致。 -/
def degeneracyConvention : QuantityConvention where
  symbol := "g1, g2"
  unit := "dimensionless multiplicity"
  reference := "level degeneracy; positive by definition, no reference state"

/-! ## Bundled two-level interface -/

/-- Bundled two-level Einstein-coefficient data: degeneracies `g1`, `g2` with
    explicit positivity proofs and the coefficients `B12` (absorption) and
    `B21` (stimulated emission).  The positivity fields are projections; the
    card statement itself carries only the explicit hypothesis `g1 ≠ 0`, which
    this bundle discharges through `TwoLevelEinstein.g1_ne_zero`.

    打包的两能级 Einstein 系数数据：简并度 `g1`、`g2` 及其显式正性证明，以及
    系数 `B12`（吸收）与 `B21`（受激发射）。正性字段就是投影；卡片陈述本身只带
    显式假设 `g1 ≠ 0`，本结构通过 `TwoLevelEinstein.g1_ne_zero` 解包它。 -/
structure TwoLevelEinstein where
  /-- Degeneracy of the lower level. / 下能级简并度。 -/
  g1 : ℝ
  /-- Degeneracy of the upper level. / 上能级简并度。 -/
  g2 : ℝ
  /-- Einstein absorption coefficient `B12`. / Einstein 吸收系数 `B12`。 -/
  B12 : ℝ
  /-- Einstein stimulated-emission coefficient `B21`. / Einstein 受激发射系数 `B21`。 -/
  B21 : ℝ
  /-- The lower-level degeneracy is positive. / 下能级简并度为正。 -/
  g1_pos : 0 < g1
  /-- The upper-level degeneracy is positive. / 上能级简并度为正。 -/
  g2_pos : 0 < g2

namespace TwoLevelEinstein

/-- The card's absorption coefficient of a bundled two-level system:
    `(g2 / g1) * B21`.

    打包两能级系统的卡片吸收系数：`(g2 / g1) * B21`。 -/
noncomputable def absorptionCoefficient (E : TwoLevelEinstein) : ℝ :=
  Einstein.absorptionCoefficient E.g1 E.g2 E.B21

/-- The detailed-balance predicate of a bundled two-level system.

    打包两能级系统的细平衡谓词。 -/
def isDetailedBalanced (E : TwoLevelEinstein) : Prop :=
  Einstein.detailedBalance E.g1 E.g2 E.B12 E.B21

/-- Instantiate the bundled interface from the shared kernel canonical
    ensemble on two levels: the two degeneracies are the kernel's level
    degeneracies, whose positivity is the kernel field
    `DiscreteEnsemble.degeneracy_pos`.  This is the explicit unpacking /
    instantiation theorem required when assumptions are carried by a structure.

    从共享 kernel 的两能级正则系综实例化本接口：两个简并度就是 kernel 的能级
    简并度，其正性由 kernel 字段 `DiscreteEnsemble.degeneracy_pos` 提供。这就是
    由结构承载假设时所需的显式解包 / 实例化定理。 -/
def ofEnsemble (E : DiscreteEnsemble (Fin 2)) (B12 B21 : ℝ) : TwoLevelEinstein where
  g1 := E.degeneracy 0
  g2 := E.degeneracy 1
  B12 := B12
  B21 := B21
  g1_pos := E.degeneracy_pos 0
  g2_pos := E.degeneracy_pos 1

end TwoLevelEinstein

end Einstein

/-
  Theory TH-000025 — Einstein A/B Coefficient Detailed-Balance Relation
  Proofs module.

  Technical algebraic lemmas used by `Statements.lean`.  All of them are
  rearrangements of the single identity `g1 * B12 = g2 * B21` and of the card's
  definition `(g2 / g1) * B21`; none of them introduces a physical assumption
  beyond the explicit non-vanishing of the denominators that occur in the
  displayed formula.

  * `detailedBalance_comm` — the relation is symmetric under swapping the two
    levels (including their coefficients).
  * `detailedBalance_iff_ratio` — `B12 / B21 = g2 / g1` (ratio form).
  * `detailedBalance_iff_perSublevel_eq` — `B12 / g2 = B21 / g1` (intrinsic
    per-sublevel coefficient form).
  * `detailedBalance_iff_exists_reduced` — both coefficients are determined by
    one reduced coefficient `k`: `B12 = k / g1` and `B21 = k / g2`.
  * `detailedBalance_scale` — the relation is invariant under a common rescaling
    of the two B coefficients (so the card's identity alone fixes only their
    ratio, not their absolute magnitude).
  * `absorptionCoefficient_eq_of_detailedBalance` and
    `detailedBalance_of_absorptionCoefficient_eq` — the two directions of the
    card's biconditional.

  理论卡 TH-000025 —— Einstein 系数细平衡关系，证明模块。

  `Statements.lean` 使用的技术性代数引理。它们全部是恒等式
  `g1 * B12 = g2 * B21` 与卡片定义 `(g2 / g1) * B21` 的代数改写；除了显示公式中
  分母的显式非零条件外，不引入任何物理假设。

  * `detailedBalance_comm` —— 交换两个能级（连同其系数）后关系对称。
  * `detailedBalance_iff_ratio` —— `B12 / B21 = g2 / g1`（比值形式）。
  * `detailedBalance_iff_perSublevel_eq` —— `B12 / g2 = B21 / g1`（内禀逐子能级
    系数形式）。
  * `detailedBalance_iff_exists_reduced` —— 两个系数由单个约化系数 `k` 决定：
    `B12 = k / g1` 且 `B21 = k / g2`。
  * `detailedBalance_scale` —— 关系在两个 B 系数共同缩放时不变（故卡片恒等式
    只固定其比值，而不固定绝对大小）。
  * `absorptionCoefficient_eq_of_detailedBalance` 与
    `detailedBalance_of_absorptionCoefficient_eq` —— 卡片双条件句的两个方向。
-/

namespace Einstein

/-! ## The biconditional, direction by direction -/

/-- If `g1 * B12 = g2 * B21` and `g1 ≠ 0`, then the card's absorption
    coefficient `(g2 / g1) * B21` equals `B12`.

    若 `g1 * B12 = g2 * B21` 且 `g1 ≠ 0`，则卡片吸收系数
    `(g2 / g1) * B21` 等于 `B12`。 -/
theorem absorptionCoefficient_eq_of_detailedBalance {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (h : detailedBalance g1 g2 B12 B21) :
    absorptionCoefficient g1 g2 B21 = B12 := by
  unfold detailedBalance at h
  unfold absorptionCoefficient
  rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ B12 hg1]

/-- If the card's absorption coefficient `(g2 / g1) * B21` equals `B12` and
    `g1 ≠ 0`, then `g1 * B12 = g2 * B21`.

    若卡片吸收系数 `(g2 / g1) * B21` 等于 `B12` 且 `g1 ≠ 0`，则
    `g1 * B12 = g2 * B21`。 -/
theorem detailedBalance_of_absorptionCoefficient_eq {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (h : absorptionCoefficient g1 g2 B21 = B12) :
    detailedBalance g1 g2 B12 B21 := by
  unfold absorptionCoefficient at h
  unfold detailedBalance
  rw [← h]
  field_simp

/-! ## Equivalent rearrangements of detailed balance -/

/-- Detailed balance is symmetric under swapping the two levels together with
    their coefficients: `g1 * B12 = g2 * B21` iff `g2 * B21 = g1 * B12`.

    细平衡在同时交换两个能级及其系数时对称：
    `g1 * B12 = g2 * B21` 当且仅当 `g2 * B21 = g1 * B12`。 -/
theorem detailedBalance_comm (g1 g2 B12 B21 : ℝ) :
    detailedBalance g1 g2 B12 B21 ↔ g2 * B21 = g1 * B12 := by
  unfold detailedBalance
  exact eq_comm

/-- Ratio form of the card's relation: for nonzero `B21` and `g1`, detailed
    balance is equivalent to `B12 / B21 = g2 / g1`.

    卡片关系的比值形式：当 `B21` 与 `g1` 非零时，细平衡等价于
    `B12 / B21 = g2 / g1`。 -/
theorem detailedBalance_iff_ratio {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hB21 : B21 ≠ 0) :
    detailedBalance g1 g2 B12 B21 ↔ B12 / B21 = g2 / g1 := by
  unfold detailedBalance
  rw [div_eq_div_iff hB21 hg1, mul_comm B12 g1]

/-- Intrinsic per-sublevel form: for nonzero degeneracies, the
    degeneracy-weighted balance is equivalent to the equality of the intrinsic
    coefficients `B12 / g2 = B21 / g1`.

    内禀逐子能级形式：当两个简并度非零时，带简并度权重的平衡等价于内禀系数相等
    `B12 / g2 = B21 / g1`。 -/
theorem detailedBalance_iff_perSublevel_eq {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) :
    detailedBalance g1 g2 B12 B21 ↔
      perSublevelAbsorption g2 B12 = perSublevelEmission g1 B21 := by
  unfold detailedBalance perSublevelAbsorption perSublevelEmission
  rw [div_eq_div_iff hg2 hg1, mul_comm B12 g1, mul_comm B21 g2]

/-- Reduced-coefficient form: for nonzero degeneracies, detailed balance holds
    iff both B coefficients come from one and the same reduced coefficient `k`,
    namely `B12 = k / g1` and `B21 = k / g2`.  This exhibits the one remaining
    degree of freedom of the identity.

    约化系数形式：当两个简并度非零时，细平衡成立当且仅当两个 B 系数来自同一个
    约化系数 `k`，即 `B12 = k / g1` 且 `B21 = k / g2`。这显示该恒等式剩下的唯一
    一个自由度。 -/
theorem detailedBalance_iff_exists_reduced {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) :
    detailedBalance g1 g2 B12 B21 ↔
      ∃ k : ℝ, B12 = k / g1 ∧ B21 = k / g2 := by
  unfold detailedBalance
  constructor
  · intro h
    refine ⟨g1 * B12, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ B12 hg1]
    · rw [h, mul_div_cancel_left₀ B21 hg2]
  · rintro ⟨k, h12, h21⟩
    rw [h12, h21]
    field_simp

/-- Detailed balance is invariant under a common rescaling `c` of the two
    B coefficients: `g1 * B12 = g2 * B21` implies
    `g1 * (c * B12) = g2 * (c * B21)`.  Hence the identity constrains only the
    ratio of the coefficients, not their absolute magnitude.

    细平衡在两个 B 系数的共同缩放 `c` 下不变：`g1 * B12 = g2 * B21` 蕴含
    `g1 * (c * B12) = g2 * (c * B21)`。因此该恒等式只约束系数之比，不约束其
    绝对大小。 -/
theorem detailedBalance_scale {g1 g2 B12 B21 : ℝ} (c : ℝ)
    (h : detailedBalance g1 g2 B12 B21) :
    detailedBalance g1 g2 (c * B12) (c * B21) := by
  unfold detailedBalance at *
  calc
    g1 * (c * B12) = c * (g1 * B12) := by ring
    _ = c * (g2 * B21) := by rw [h]
    _ = g2 * (c * B21) := by ring

/-! ## Bundled interface: projections and unpacking -/

namespace TwoLevelEinstein

/-- The lower-level degeneracy of a bundled two-level system is nonzero; this
    is the explicit projection of the structure field `g1_pos`.

    打包两能级系统的下能级简并度非零；这是结构字段 `g1_pos` 的显式投影。 -/
theorem g1_ne_zero (E : TwoLevelEinstein) : E.g1 ≠ 0 :=
  ne_of_gt E.g1_pos

/-- The upper-level degeneracy of a bundled two-level system is nonzero.

    打包两能级系统的上能级简并度非零。 -/
theorem g2_ne_zero (E : TwoLevelEinstein) : E.g2 ≠ 0 :=
  ne_of_gt E.g2_pos

end TwoLevelEinstein

end Einstein

/-
  Theory TH-000025 — Einstein A/B Coefficient Detailed-Balance Relation
  Statements module.

  This module states the theory card's assertion as a machine-checked theorem
  and records its equivalent formulations:

  * `absorptionCoefficient_eq_iff` — the card's biconditional: for `g1 ≠ 0`,
    the absorption coefficient `(g2 / g1) * B21` equals `B12` if and only if
    `g1 * B12 = g2 * B21`.
  * `absorptionCoefficient_eq_iff_ratio` — the same statement in the textbook
    ratio form `B12 / B21 = g2 / g1`.
  * `TwoLevelEinstein.absorptionCoefficient_eq_iff` — the bundled version whose
    positivity fields are discharged through the explicit projections
    `TwoLevelEinstein.g1_ne_zero` / `g2_ne_zero`.
  * `ensemble_absorptionCoefficient_eq_iff` — instantiation on the shared kernel
    canonical ensemble `ChemLean.Kernel.DiscreteEnsemble (Fin 2)`, whose
    `degeneracy_pos` field supplies the non-vanishing condition.
  * `nontriviality_*` — concrete witnesses showing that the biconditional is
    satisfiable, that it can fail, and that it is not the empty relation.

  No photochemical quantum yield, no kinetic model and no spontaneous-emission
  `A21` relation is asserted; the card explicitly leaves those to additional
  kinetic assumptions.

  理论卡 TH-000025 —— Einstein 系数细平衡关系，陈述模块。

  本模块把理论卡的断言陈述为机器可检验定理，并记录其等价形式：

  * `absorptionCoefficient_eq_iff` —— 卡片双条件句：当 `g1 ≠ 0` 时，吸收系数
    `(g2 / g1) * B21` 等于 `B12` 当且仅当 `g1 * B12 = g2 * B21`。
  * `absorptionCoefficient_eq_iff_ratio` —— 同一陈述的教科书比值形式
    `B12 / B21 = g2 / g1`。
  * `TwoLevelEinstein.absorptionCoefficient_eq_iff` —— 打包版本，其正性字段通过
    显式投影 `TwoLevelEinstein.g1_ne_zero` / `g2_ne_zero` 解包。
  * `ensemble_absorptionCoefficient_eq_iff` —— 在共享 kernel 正则系综
    `ChemLean.Kernel.DiscreteEnsemble (Fin 2)` 上的实例化，其
    `degeneracy_pos` 字段提供非零条件。
  * `nontriviality_*` —— 具体见证，说明该双条件句可满足、可以失败、且不是空关系。

  本模块不声称光化学量子产率、动力学模型或自发辐射 `A21` 的关系；卡片明确把这些
  留给额外的动力学假设。
-/

open ChemLean.Kernel

namespace Einstein

/-! ## The theory card's biconditional -/

/-- **Main theorem (card statement).**  For two levels with degeneracies
    `g1`, `g2` and Einstein coefficients `B12` (absorption) and `B21`
    (stimulated emission), the absorption coefficient defined by the card as
    `(g2 / g1) * B21` equals `B12` if and only if `g1 * B12 = g2 * B21`, the
    degeneracy-weighted detailed-balance relation.  The only side condition is
    `g1 ≠ 0`, needed because `g1` occurs in the denominator; the card's
    degeneracies are positive multiplicities, so this always holds for a
    physical level (see `report.json` premise gaps).

    **主定理（卡片陈述）。** 对简并度 `g1`、`g2` 与 Einstein 系数 `B12`（吸收）、
    `B21`（受激发射），卡片定义的吸收系数 `(g2 / g1) * B21` 等于 `B12` 当且仅当
    `g1 * B12 = g2 * B21`，即带简并度权重的细致平衡关系。唯一的附加条件是
    `g1 ≠ 0`（因为 `g1` 出现在分母）；卡片的简并度是正的多重度，故对物理能级
    自动成立（见 `report.json` 的 premise gaps）。 -/
theorem absorptionCoefficient_eq_iff {g1 g2 B12 B21 : ℝ} (hg1 : g1 ≠ 0) :
    absorptionCoefficient g1 g2 B21 = B12 ↔ detailedBalance g1 g2 B12 B21 := by
  constructor
  · exact detailedBalance_of_absorptionCoefficient_eq hg1
  · exact absorptionCoefficient_eq_of_detailedBalance hg1

/-- The card's biconditional in the textbook ratio form: for nonzero `g1` and
    `B21`, `(g2 / g1) * B21 = B12` iff `B12 / B21 = g2 / g1`.

    卡片双条件句的教科书比值形式：当 `g1` 与 `B21` 非零时，
    `(g2 / g1) * B21 = B12` 当且仅当 `B12 / B21 = g2 / g1`。 -/
theorem absorptionCoefficient_eq_iff_ratio {g1 g2 B12 B21 : ℝ}
    (hg1 : g1 ≠ 0) (hB21 : B21 ≠ 0) :
    absorptionCoefficient g1 g2 B21 = B12 ↔ B12 / B21 = g2 / g1 :=
  (absorptionCoefficient_eq_iff hg1).trans (detailedBalance_iff_ratio hg1 hB21)

/-! ## Bundled and kernel-instantiated forms -/

namespace TwoLevelEinstein

/-- The card statement for a bundled two-level system.  The side condition
    `g1 ≠ 0` is discharged by the projection `g1_ne_zero`, so this theorem is
    the interface-level form of `Einstein.absorptionCoefficient_eq_iff` for
    structures carrying degeneracy positivity.

    打包两能级系统的卡片陈述。附加条件 `g1 ≠ 0` 由投影 `g1_ne_zero` 解包，因此
    本定理是 `Einstein.absorptionCoefficient_eq_iff` 在承载简并度正性的结构上的
    接口层形式。 -/
theorem absorptionCoefficient_eq_iff (E : TwoLevelEinstein) :
    E.absorptionCoefficient = E.B12 ↔ E.isDetailedBalanced := by
  unfold absorptionCoefficient isDetailedBalanced
  exact Einstein.absorptionCoefficient_eq_iff (ne_of_gt E.g1_pos)

end TwoLevelEinstein

/-- Instantiation on the shared kernel canonical ensemble over two levels.  The
    kernel field `DiscreteEnsemble.degeneracy_pos` supplies positivity of both
    degeneracies, so the card's biconditional holds without further hypotheses
    on the ensemble.

    在两能级上的共享 kernel 正则系综上实例化。kernel 字段
    `DiscreteEnsemble.degeneracy_pos` 提供两个简并度的正性，因此卡片双条件句对
    该系综无需额外假设即成立。 -/
theorem ensemble_absorptionCoefficient_eq_iff (E : DiscreteEnsemble (Fin 2))
    (B12 B21 : ℝ) :
    absorptionCoefficient (E.degeneracy 0) (E.degeneracy 1) B21 = B12 ↔
      detailedBalance (E.degeneracy 0) (E.degeneracy 1) B12 B21 :=
  absorptionCoefficient_eq_iff (ne_of_gt (E.degeneracy_pos 0))

/-! ## Non-triviality witnesses -/

/-- Satisfiability witness: with `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 2`, both
    the card's coefficient identity and detailed balance hold.  This shows that
    the hypotheses of the main theorem are simultaneously satisfiable.

    可满足性见证：取 `g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 2`，卡片系数恒等式与
    细平衡同时成立。这说明主定理的假设可同时满足。 -/
theorem nontriviality_witness :
    absorptionCoefficient 2 1 2 = (1 : ℝ) ∧ detailedBalance 2 1 1 2 := by
  constructor <;> norm_num [absorptionCoefficient, detailedBalance]

/-- Failure witness: with `g1 = 2`, `g2 = 1`, `B12 = 1`, `B21 = 1`, the card's
    absorption coefficient is `1 / 2 ≠ 1` and detailed balance fails.  This
    shows that the biconditional has content in both directions and is not
    satisfied by every quadruple.

    失败见证：取 `g1 = 2`、`g2 = 1`、`B12 = 1`、`B21 = 1`，卡片吸收系数为
    `1 / 2 ≠ 1`，细平衡不成立。这说明双条件句两个方向都有内容，并非任意四元组
    都满足。 -/
theorem nontriviality_counterexample :
    absorptionCoefficient 2 1 1 ≠ (1 : ℝ) ∧ ¬ detailedBalance 2 1 1 1 := by
  constructor <;> norm_num [absorptionCoefficient, detailedBalance]

/-- Non-vacuity witness: detailed balance has a solution with both B
    coefficients nonzero, so the relation is not the empty relation.

    非空性见证：细平衡存在两个 B 系数都非零的解，故该关系不是空关系。 -/
theorem nontriviality_nonvacuous :
    ∃ g1 g2 B12 B21 : ℝ,
      detailedBalance g1 g2 B12 B21 ∧ B12 ≠ 0 ∧ B21 ≠ 0 :=
  ⟨2, 1, 1, 2, by norm_num [detailedBalance], by norm_num, by norm_num⟩

end Einstein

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
