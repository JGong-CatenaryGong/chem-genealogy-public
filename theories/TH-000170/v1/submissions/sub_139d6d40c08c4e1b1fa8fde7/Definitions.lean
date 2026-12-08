/-
  TH-000170 — Debye–Hückel Limiting Law and Ionic Strength
  Definitions module.

  This module fixes the formal model of the theory card.  The card states that
  for a dilute strong electrolyte

      log₁₀ γ± = -A |z₊ z₋| √I,        I = ½ ∑ᵢ bᵢ zᵢ²,

  where `γ±` is the mean ionic activity coefficient, `z₊` and `z₋` are the cation
  and anion charge numbers, `bᵢ` is the molality of ion `i`, and `A > 0` depends
  on solvent and temperature.

  * `ionicStrength b z` is the ionic strength `I = ½ ∑ᵢ bᵢ zᵢ²` of a finite ion
    inventory: `b i` is the molality of ion species `i` (mol kg⁻¹) and `z i` its
    charge number (dimensionless).  The sum runs over all ion species in the
    solution, so `I` is a *total* charge-weighted concentration rather than the
    concentration of a single salt.
  * `debyeHuckelLogGamma A zP zM I` is the limiting-law exponent
    `-A |z₊ z₋| √I`, i.e. the base-10 logarithm of the mean ionic activity
    coefficient predicted by the limiting law.
  * `meanActivityCoefficient A zP zM I` is `γ± = 10 ^ (-A |z₊ z₋| √I)`, the
    limiting-law value of the mean ionic activity coefficient.  It is taken
    directly from the card's equation rather than reconstructed from separate
    single-ion activity coefficients.
  * `binaryMolality νP νM m` and `binaryCharge zP zM` encode a single strong
    binary electrolyte dissociating completely into `νP` cations of charge
    number `zP` and `νM` anions of charge number `zM`, at salt molality `m`:
    the ionic molalities are `b₊ = νP m`, `b₋ = νM m`.
  * `molalityDimension` and `ionicStrengthQuantity` attach the amount-per-mass
    dimension of molality to `I`, using the shared kernel `Dimension` and
    `Quantity` interfaces; `ionicStrengthConvention` and
    `meanActivityConvention` record the unit and reference-state conventions
    through the shared kernel `QuantityConvention` interface.

  The elementary algebraic identities proved here are the ones used later:
  nonnegativity of `I` for nonnegative molalities, additivity over superposed
  ion inventories, homogeneity in the molalities (linearity of `I` in `b`),
  homogeneity of degree two in the charge numbers (quadratic dependence on
  `z`), and the reduction of `I` to the binary-salt form
  `½ m (νP zP² + νM zM²)`.  The electroneutrality identity that turns this into
  `½ m (νP + νM) |zP zM|` is proved in `Proofs.lean`.

  理论卡 TH-000170 —— Debye–Hückel 极限定律与离子强度，定义模块。

  本模块固定理论卡的形式化模型。理论卡陈述：对稀的强电解质溶液，

      log₁₀ γ± = -A |z₊ z₋| √I,        I = ½ ∑ᵢ bᵢ zᵢ²,

  其中 `γ±` 为平均离子活度系数，`z₊`、`z₋` 为正负离子电荷数，`bᵢ` 为离子 `i`
  的质量摩尔浓度，`A > 0` 取决于溶剂与温度。

  * `ionicStrength b z` 是有限离子集合的离子强度 `I = ½ ∑ᵢ bᵢ zᵢ²`：
    `b i` 是离子物种 `i` 的质量摩尔浓度（mol kg⁻¹），`z i` 是其电荷数
    （无量纲）。求和遍历溶液中的全部离子物种，因此 `I` 是*总*电荷加权浓度，
    而不是单一盐的浓度。
  * `debyeHuckelLogGamma A zP zM I` 是极限定律的指数 `-A |z₊ z₋| √I`，
    即极限定律所预言的平均离子活度系数的以 10 为底的对数。
  * `meanActivityCoefficient A zP zM I` 是 `γ± = 10 ^ (-A |z₊ z₋| √I)`，
    即平均离子活度系数的极限定律取值。它直接取自理论卡方程，而不是由各单一
    离子活度系数重构。
  * `binaryMolality νP νM m` 与 `binaryCharge zP zM` 编码单一强二元电解质完全
    解离为 `νP` 个电荷数 `zP` 的阳离子与 `νM` 个电荷数 `zM` 的阴离子，盐的
    质量摩尔浓度为 `m`：离子的质量摩尔浓度为 `b₊ = νP m`、`b₋ = νM m`。
  * `molalityDimension` 与 `ionicStrengthQuantity` 借助共享 kernel 的
    `Dimension` 与 `Quantity` 接口，把质量摩尔浓度的“物质的量每质量”量纲赋予
    `I`；`ionicStrengthConvention` 与 `meanActivityConvention` 通过共享 kernel
    的 `QuantityConvention` 接口记录单位与参考态约定。

  此处证明的初等代数恒等式为后文所用：非负质量摩尔浓度下 `I` 非负；离子集合
  叠加时 `I` 可加；`I` 关于质量摩尔浓度一次齐次（对 `b` 线性）；`I` 关于电荷数
  二次齐次（对 `z` 二次）；以及 `I` 化为二元盐形式
  `½ m (νP zP² + νM zM²)`。把后者化为 `½ m (νP + νM) |zP zM|` 的电中性恒等式在
  `Proofs.lean` 中证明。
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace DebyeHuckel

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Ionic strength of a finite ion inventory,
`I = ½ ∑ᵢ bᵢ zᵢ²`: `b i` is the molality of ion species `i` and `z i` its charge
number.  The sum runs over every ion species in the solution, so the ionic
strength is a total charge-weighted molality rather than the molality of one
salt.

有限离子集合的离子强度，`I = ½ ∑ᵢ bᵢ zᵢ²`：`b i` 是离子物种 `i` 的质量摩尔
浓度，`z i` 是其电荷数。求和遍历溶液中的全部离子物种，因此离子强度是总电荷
加权质量摩尔浓度，而不是单一盐的质量摩尔浓度。 -/
def ionicStrength (b z : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, b i * (z i) ^ 2

/-- The dimension of molality, amount of substance per mass, `N·M⁻¹`.

质量摩尔浓度的量纲：物质的量每质量，`N·M⁻¹`。 -/
def molalityDimension : ChemLean.Kernel.Dimension :=
  { N := 1, M := -1 }

/-- Ionic strength as a dimensioned quantity on the molality scale.

按质量摩尔浓度标度赋予量纲的离子强度。 -/
def ionicStrengthQuantity (b z : ι → ℝ) :
    ChemLean.Kernel.Quantity molalityDimension :=
  ⟨ionicStrength b z⟩

/-- Unit and reference-state convention for the ionic strength `I`: molality
scale (mol kg⁻¹), with the infinite-dilution reference in which `γ± → 1` as
`I → 0`.

离子强度 `I` 的单位与参考态约定：质量摩尔浓度标度（mol kg⁻¹），采用无限稀释
参考态，即 `I → 0` 时 `γ± → 1`。 -/
def ionicStrengthConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "I"
  unit := "mol kg⁻¹"
  reference := "molality scale; infinite-dilution reference, γ± → 1 as I → 0"

/-- Unit and reference-state convention for the mean ionic activity coefficient
`γ±`: dimensionless, normalized to `1` at infinite dilution (`I → 0`).

平均离子活度系数 `γ±` 的单位与参考态约定：无量纲，在无限稀释（`I → 0`）处
归一为 `1`。 -/
def meanActivityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "γ±"
  unit := "dimensionless"
  reference := "mean ionic activity coefficient, γ± → 1 as I → 0"

/-- The Debye–Hückel limiting-law exponent `-A |z₊ z₋| √I`, equal to
`log₁₀ γ±` for the limiting law.  `A > 0` depends on solvent and temperature,
`zP` and `zM` are the cation and anion charge numbers, and `I` is the ionic
strength.

Debye–Hückel 极限定律的指数 `-A |z₊ z₋| √I`，在极限定律下等于 `log₁₀ γ±`。
`A > 0` 取决于溶剂与温度，`zP`、`zM` 为正负离子电荷数，`I` 为离子强度。 -/
def debyeHuckelLogGamma (A zP zM I : ℝ) : ℝ :=
  -A * |zP * zM| * Real.sqrt I

/-- The mean ionic activity coefficient `γ±` predicted by the Debye–Hückel
limiting law, `γ± = 10 ^ (-A |z₊ z₋| √I)`.

Debye–Hückel 极限定律所预言的平均离子活度系数，
`γ± = 10 ^ (-A |z₊ z₋| √I)`。 -/
def meanActivityCoefficient (A zP zM I : ℝ) : ℝ :=
  (10 : ℝ) ^ debyeHuckelLogGamma A zP zM I

/-- Cation and anion molalities of a completely dissociated binary strong
electrolyte: `b₊ = νP m`, `b₋ = νM m`.

完全解离的二元强电解质中阳离子与阴离子的质量摩尔浓度：`b₊ = νP m`、
`b₋ = νM m`。 -/
def binaryMolality (νP νM m : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then νP * m else νM * m

/-- Cation and anion charge numbers of a binary electrolyte: `z₊ = zP > 0` and
`z₋ = zM < 0`.

二元电解质中阳离子与阴离子的电荷数：`z₊ = zP > 0`、`z₋ = zM < 0`。 -/
def binaryCharge (zP zM : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then zP else zM

/-! ### Elementary identities for the ionic strength

These lemmas are the algebraic backbone of the ionic-strength definition:
nonnegativity, additivity over superposed ion inventories, linearity in the
molalities, quadratic dependence on the charge numbers, and the binary-salt
reduction.

以下引理是离子强度定义的代数骨架：非负性、离子集合叠加时的可加性、对质量摩尔
浓度的线性、对电荷数的二次依赖，以及二元盐的归约。 -/

/-- The ionic strength is nonnegative when all molalities are nonnegative.

所有质量摩尔浓度非负时，离子强度非负。 -/
theorem ionicStrength_nonneg (b z : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ ionicStrength b z := by
  unfold ionicStrength
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (sq_nonneg (z i))

/-- The ionic strength is additive over superposed ion inventories: the
contributions of all ion species add, which is why `I` depends on the total
charge-weighted concentration rather than on a single salt's concentration.

离子强度对叠加的离子集合可加：全部离子物种的贡献相加，这正是 `I` 取决于总
电荷加权浓度而非单一盐浓度的原因。 -/
theorem ionicStrength_add (b₁ b₂ z : ι → ℝ) :
    ionicStrength (b₁ + b₂) z = ionicStrength b₁ z + ionicStrength b₂ z := by
  unfold ionicStrength
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- `I` is linear in the molalities: scaling every ion molality by `c ≥ 0`
scales the ionic strength by `c`.

`I` 关于质量摩尔浓度线性：把每个离子的质量摩尔浓度乘以 `c ≥ 0`，离子强度乘以
`c`。 -/
theorem ionicStrength_smul_molality (c : ℝ) (b z : ι → ℝ) :
    ionicStrength (fun i => c * b i) z = c * ionicStrength b z := by
  unfold ionicStrength
  calc
    (1 / 2) * ∑ i, (c * b i) * (z i) ^ 2
        = (1 / 2) * (c * ∑ i, b i * (z i) ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = c * ((1 / 2) * ∑ i, b i * (z i) ^ 2) := by ring

/-- `I` depends quadratically on the charge numbers: scaling every charge number
by `c` scales the ionic strength by `c²`.

`I` 关于电荷数二次依赖：把每个电荷数乘以 `c`，离子强度乘以 `c²`。 -/
theorem ionicStrength_smul_charge (c : ℝ) (b z : ι → ℝ) :
    ionicStrength b (fun i => c * z i) = c ^ 2 * ionicStrength b z := by
  unfold ionicStrength
  calc
    (1 / 2) * ∑ i, b i * (c * z i) ^ 2
        = (1 / 2) * (c ^ 2 * ∑ i, b i * (z i) ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = c ^ 2 * ((1 / 2) * ∑ i, b i * (z i) ^ 2) := by ring

/-- Ionic strength of a completely dissociated binary strong electrolyte:
`I = ½ m (νP zP² + νM zM²)`.

完全解离的二元强电解质溶液的离子强度：
`I = ½ m (νP zP² + νM zM²)`。 -/
theorem ionicStrength_binary (νP νM zP zM m : ℝ) :
    ionicStrength (binaryMolality νP νM m) (binaryCharge zP zM) =
      (1 / 2) * m * (νP * zP ^ 2 + νM * zM ^ 2) := by
  simp [ionicStrength, binaryMolality, binaryCharge, Fin.sum_univ_two]
  ring

/-- At zero ionic strength the limiting-law exponent vanishes.

离子强度为零时，极限定律的指数为零。 -/
theorem debyeHuckelLogGamma_zero (A zP zM : ℝ) :
    debyeHuckelLogGamma A zP zM 0 = 0 := by
  unfold debyeHuckelLogGamma
  simp

/-- At zero ionic strength the limiting law gives `γ± = 1`.

离子强度为零时，极限定律给出 `γ± = 1`。 -/
theorem meanActivityCoefficient_zero (A zP zM : ℝ) :
    meanActivityCoefficient A zP zM 0 = 1 := by
  unfold meanActivityCoefficient
  rw [debyeHuckelLogGamma_zero]
  exact Real.rpow_zero 10

/-- The limiting-law mean ionic activity coefficient is strictly positive.

极限定律给出的平均离子活度系数严格为正。 -/
theorem meanActivityCoefficient_pos (A zP zM I : ℝ) :
    0 < meanActivityCoefficient A zP zM I := by
  unfold meanActivityCoefficient
  exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) _

end DebyeHuckel
