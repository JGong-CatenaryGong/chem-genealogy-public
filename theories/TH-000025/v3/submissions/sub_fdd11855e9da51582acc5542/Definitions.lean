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
import ChemLean.Kernel.StatMech
import ChemLean.Kernel.Units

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
