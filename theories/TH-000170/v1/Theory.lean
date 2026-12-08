/-
  TH-000170 — Debye–Hückel Limiting Law and Ionic Strength
  Root module.

  The theory card states that, for a dilute strong electrolyte, the mean ionic
  activity coefficient obeys the Debye–Hückel limiting law

      log₁₀ γ± = -A |z₊ z₋| √I,        I = ½ ∑ᵢ bᵢ zᵢ²,

  where `γ±` is the mean ionic activity coefficient, `z₊` and `z₋` are the
  cation and anion charge numbers, `bᵢ` is the molality of ion `i`, and `A > 0`
  depends on solvent and temperature.  Thus `I` is linear in molality but
  quadratic in charge.  The mean activity coefficient approaches `1` as
  `I → 0`.  The limiting law assumes strong electrolytes, complete
  dissociation, and a dilute screened-Coulombic regime with no ion pairing or
  specific-ion effects; extended forms are required at higher ionic strength,
  and `A` is not a universal constant across solvents or temperatures.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model: the ionic strength
    `ionicStrength b z = ½ ∑ᵢ bᵢ zᵢ²` over a finite ion inventory; the
    limiting-law exponent `debyeHuckelLogGamma A zP zM I = -A |z₊ z₋| √I`; the
    mean ionic activity coefficient `meanActivityCoefficient A zP zM I =
    10 ^ (-A |z₊ z₋| √I)`; the binary-salt molalities `binaryMolality νP νM m`
    and charge numbers `binaryCharge zP zM`; and the unit/reference conventions
    for `I` and `γ±` through the shared kernel `QuantityConvention` interface.
    The elementary identities `ionicStrength_nonneg`, `ionicStrength_add`,
    `ionicStrength_smul_molality`, `ionicStrength_smul_charge`,
    `ionicStrength_binary`, `debyeHuckelLogGamma_zero`,
    `meanActivityCoefficient_zero` and `meanActivityCoefficient_pos` are proved
    there.
  * `Proofs.lean` derives the physics: electroneutrality gives
    `νP zP² + νM zM² = (νP + νM) |zP zM|` (`binary_charge_weighted_sum`), hence
    the single-salt ionic strength `I = ½ m (νP + νM) |zP zM|`
    (`ionicStrength_binary_salt`); the base-10 logarithm of the limiting-law
    coefficient is the exponent (`logb_meanActivityCoefficient`); the
    coefficient is at most one (`meanActivityCoefficient_le_one`), strictly
    below one at positive ionic strength (`meanActivityCoefficient_lt_one`,
    `meanActivityCoefficient_ne_one`), equal to one exactly at `I = 0`
    (`meanActivityCoefficient_eq_one_iff`), and tends to one as `I → 0⁺`
    (`meanActivityCoefficient_tendsto_one`); it is antitone in `I`
    (`meanActivityCoefficient_antitoneOn`) and strictly antitone in the
    solvent/temperature coefficient `A`
    (`meanActivityCoefficient_strictAntiOn_parameter`).
  * `Statements.lean` states the card-level capstone
    `debyeHuckel_limiting_law` and provides the concrete 1:1 and 2:1 strong
    electrolyte witnesses `witness_NaCl_*` and `witness_CaCl2_*`, whose
    evaluated values `I = 1`, `log₁₀ γ± = -1` and `I = 3`,
    `log₁₀ γ± = -2√3` show that the hypotheses are simultaneously satisfiable
    and the formulas are not vacuous.
  * `Theory.lean` (this file) imports the modules as the entry point.

  Fidelity.  The ionic strength is a sum over all ion species, so it is a
  total charge-weighted molality and not the concentration of one salt; the
  single-salt reduction is a *derived* theorem that uses complete dissociation
  and electroneutrality.  The card's equation is read by taking the limiting
  law as the model's definition of `log₁₀ γ±`; the mean ionic activity
  coefficient is not reconstructed from separate single-ion coefficients, and
  this modelling decision is recorded in `report.json.definition_decisions`.
  `A` is an explicit positive parameter (no numerical value or closed formula is
  hardcoded), and the statement that it is not universal is formalized as strict
  antitonicity of `γ±` in `A` at fixed positive ionic strength.  The card gives
  no numerical dilute-solution boundary and no extended form; the algebraic law
  is stated on `I ≥ 0` but is only claimed applicable in the dilute regime, and
  this applicability boundary is recorded in `report.json.premise_gaps`.  No
  shared kernel interface exists for ionic strength or mean ionic activity
  coefficients, so the corresponding notions are local provisional definitions,
  registered in `manifest.json.provisional_definitions`; the shared
  `ChemLean.Kernel.Units` interface is reused for the unit and reference-state
  conventions.

  理论卡 TH-000170 —— Debye–Hückel 极限定律与离子强度，根模块。

  理论卡陈述：对稀的强电解质溶液，平均离子活度系数服从 Debye–Hückel 极限定律

      log₁₀ γ± = -A |z₊ z₋| √I,        I = ½ ∑ᵢ bᵢ zᵢ²,

  其中 `γ±` 为平均离子活度系数，`z₊`、`z₋` 为正负离子电荷数，`bᵢ` 为离子 `i`
  的质量摩尔浓度，`A > 0` 取决于溶剂与温度。因此 `I` 与质量摩尔浓度成线性关系、
  与电荷数成二次关系。当 `I → 0` 时平均活度系数趋于 `1`。该极限定律假设强电解
  质、完全解离、稀溶液屏蔽库仑区域，且无离子缔合或特定离子效应；离子强度较高时
  须使用扩展形式，且 `A` 在不同溶剂或温度下并非普适常数。

  工件组织如下。

  * `Definitions.lean` 固定模型：有限离子集合上的离子强度
    `ionicStrength b z = ½ ∑ᵢ bᵢ zᵢ²`；极限定律的指数
    `debyeHuckelLogGamma A zP zM I = -A |z₊ z₋| √I`；平均离子活度系数
    `meanActivityCoefficient A zP zM I = 10 ^ (-A |z₊ z₋| √I)`；二元盐的
    质量摩尔浓度 `binaryMolality νP νM m` 与电荷数 `binaryCharge zP zM`；以及
    通过共享 kernel 的 `QuantityConvention` 接口给出的 `I` 与 `γ±` 的单位/参考
    态约定。初等恒等式 `ionicStrength_nonneg`、`ionicStrength_add`、
    `ionicStrength_smul_molality`、`ionicStrength_smul_charge`、
    `ionicStrength_binary`、`debyeHuckelLogGamma_zero`、
    `meanActivityCoefficient_zero` 与 `meanActivityCoefficient_pos` 在此证明。
  * `Proofs.lean` 推导物理内容：电中性给出
    `νP zP² + νM zM² = (νP + νM) |zP zM|`（`binary_charge_weighted_sum`），
    故单一盐的离子强度为 `I = ½ m (νP + νM) |zP zM|`
    （`ionicStrength_binary_salt`）；极限定律系数的以 10 为底的对数等于该指数
    （`logb_meanActivityCoefficient`）；系数不超过 1
    （`meanActivityCoefficient_le_one`），在正离子强度下严格小于 1
    （`meanActivityCoefficient_lt_one`、`meanActivityCoefficient_ne_one`），
    恰在 `I = 0` 处等于 1（`meanActivityCoefficient_eq_one_iff`），且
    `I → 0⁺` 时趋于 1（`meanActivityCoefficient_tendsto_one`）；它关于 `I`
    反单调（`meanActivityCoefficient_antitoneOn`），关于溶剂/温度系数 `A` 严格
    反单调（`meanActivityCoefficient_strictAntiOn_parameter`）。
  * `Statements.lean` 陈述卡片级总定理 `debyeHuckel_limiting_law`，并给出具体的
    1:1 与 2:1 强电解质见证 `witness_NaCl_*` 与 `witness_CaCl2_*`，其求值
    `I = 1`、`log₁₀ γ± = -1` 与 `I = 3`、`log₁₀ γ± = -2√3` 说明假设可同时
    满足、公式非空。
  * `Theory.lean`（本文件）作为入口 import 上述模块。

  忠实性。离子强度是对全部离子物种求和，因此它是总电荷加权质量摩尔浓度，而不是
  单一盐的浓度；单一盐的归约是利用完全解离与电中性*导出*的定理。理论卡的方程按
  “极限定律直接给出 `log₁₀ γ±`”的方式解读：平均离子活度系数不由各单一离子活度
  系数重构，这一建模决定记录在 `report.json.definition_decisions` 中。`A` 是显式
  正参数（不硬编码数值或闭式公式），而“`A` 非普适”形式化为：在固定正离子强度
  下 `γ±` 关于 `A` 严格递减（严格反单调）。理论卡没有给出稀溶液边界的数值，也没有给出扩展形式；
  代数定律陈述在 `I ≥ 0` 上，但只声称在稀溶液区域适用，这一适用域边界记录在
  `report.json.premise_gaps` 中。共享 kernel 没有离子强度或平均离子活度系数的
  接口，因此相应概念是本地临时定义，登记在
  `manifest.json.provisional_definitions` 中；单位与参考态约定复用共享的
  `ChemLean.Kernel.Units` 接口。
-/
import Statements
