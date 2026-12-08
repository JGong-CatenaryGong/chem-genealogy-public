/-
  TH-000170 — Debye–Hückel Limiting Law and Ionic Strength
  Proofs module.

  This module derives the physical content of the theory card from the
  definitions.

  * `binary_charge_weighted_sum` is the electroneutrality identity
    `νP zP² + νM zM² = (νP + νM) |zP zM|` for a salt with
    `νP zP + νM zM = 0`, `zP > 0`, `zM < 0`.
  * `ionicStrength_binary_salt` specializes the ionic-strength definition to a
    completely dissociated binary strong electrolyte and obtains
    `I = ½ m (νP + νM) |zP zM|`, i.e. `I` is linear in the salt molality and
    involves the product of the charge numbers.
  * `logb_meanActivityCoefficient` identifies the base-10 logarithm of the
    limiting-law mean ionic activity coefficient with `-A |zP zM| √I`, which is
    the card's equation `log₁₀ γ± = -A |z₊ z₋| √I`.
  * `meanActivityCoefficient_eq_one_iff` shows that ideality `γ± = 1` is
    attained exactly at `I = 0`; `meanActivityCoefficient_lt_one` shows strict
    non-ideality for every `I > 0`; `meanActivityCoefficient_le_one` gives the
    non-strict bound on `I ≥ 0`.
  * `meanActivityCoefficient_tendsto_one` is the card's boundary statement
    `γ± → 1` as `I → 0`.
  * `meanActivityCoefficient_antitoneOn` shows that, at fixed charge numbers and
    fixed `A`, the deviation from ideality grows with the ionic strength.
  * `meanActivityCoefficient_strictAntiOn_parameter` shows that `A` is a genuine
    non-universal parameter: for fixed positive ionic strength the predicted
    `γ±` is strictly decreasing in `A`, so two solvents or temperatures with
    different `A` give different predictions.

  理论卡 TH-000170 —— Debye–Hückel 极限定律与离子强度，证明模块。

  本模块由定义推导理论卡的物理内容。

  * `binary_charge_weighted_sum` 是电中性恒等式
    `νP zP² + νM zM² = (νP + νM) |zP zM|`，条件是
    `νP zP + νM zM = 0`、`zP > 0`、`zM < 0`。
  * `ionicStrength_binary_salt` 把离子强度定义特化到完全解离的二元强电解质，
    得到 `I = ½ m (νP + νM) |zP zM|`，即 `I` 关于盐的质量摩尔浓度线性，并
    含有电荷数之积。
  * `logb_meanActivityCoefficient` 把极限定律下平均离子活度系数的以 10 为底的
    对数等同为 `-A |zP zM| √I`，即理论卡方程 `log₁₀ γ± = -A |z₊ z₋| √I`。
  * `meanActivityCoefficient_eq_one_iff` 说明理想性 `γ± = 1` 恰在 `I = 0` 处
    取得；`meanActivityCoefficient_lt_one` 说明对每个 `I > 0` 都有严格非理想性；
    `meanActivityCoefficient_le_one` 给出 `I ≥ 0` 上的非严格界。
  * `meanActivityCoefficient_tendsto_one` 是理论卡的边界陈述：`I → 0` 时
    `γ± → 1`。
  * `meanActivityCoefficient_antitoneOn` 说明在电荷数与 `A` 固定时，偏离理想性
    随离子强度单调增长。
  * `meanActivityCoefficient_strictAntiOn_parameter` 说明 `A` 是真正的非普适
    参数：在固定正离子强度下，所预言的 `γ±` 关于 `A` 严格递减，因此 `A` 不同的
    两种溶剂或温度给出不同的预言。
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace DebyeHuckel

open Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]

/-! ### Electroneutrality and the binary-salt ionic strength

The electroneutrality condition `νP zP + νM zM = 0` of a salt makes the
charge-weighted sum `νP zP² + νM zM²` factor as `(νP + νM) |zP zM|`.  This is
the algebraic step that turns the general ionic-strength definition into the
single-salt formula.

电中性条件 `νP zP + νM zM = 0` 使电荷加权和 `νP zP² + νM zM²` 分解为
`(νP + νM) |zP zM|`。这是把一般离子强度定义化为单一盐公式的代数步骤。 -/

/-- Electroneutrality identity for a binary salt: if `νP zP + νM zM = 0`,
`zP > 0` and `zM < 0`, then `νP zP² + νM zM² = (νP + νM) |zP zM|`.

二元盐的电中性恒等式：若 `νP zP + νM zM = 0`、`zP > 0`、`zM < 0`，则
`νP zP² + νM zM² = (νP + νM) |zP zM|`。 -/
theorem binary_charge_weighted_sum {νP νM zP zM : ℝ}
    (hElec : νP * zP + νM * zM = 0) (hzP : 0 < zP) (hzM : zM < 0) :
    νP * zP ^ 2 + νM * zM ^ 2 = (νP + νM) * |zP * zM| := by
  rw [abs_mul, abs_of_pos hzP, abs_of_neg hzM]
  linear_combination (zP + zM) * hElec

/-- Ionic strength of a completely dissociated binary strong electrolyte,
`I = ½ m (νP + νM) |zP zM|`.  In particular `I` is linear in the salt molality
`m` and quadratic in the charge numbers.

完全解离的二元强电解质溶液的离子强度，`I = ½ m (νP + νM) |zP zM|`。特别地，
`I` 关于盐的质量摩尔浓度 `m` 线性，关于电荷数二次。 -/
theorem ionicStrength_binary_salt (νP νM zP zM m : ℝ)
    (hElec : νP * zP + νM * zM = 0) (hzP : 0 < zP) (hzM : zM < 0) :
    ionicStrength (binaryMolality νP νM m) (binaryCharge zP zM) =
      (1 / 2) * m * (νP + νM) * |zP * zM| := by
  rw [ionicStrength_binary,
    binary_charge_weighted_sum hElec hzP hzM]
  ring

/-! ### The limiting-law logarithm and its boundary behaviour

The base-10 logarithm of the limiting-law mean activity coefficient is the
card's exponent `-A |zP zM| √I`.  Since `A > 0` and `|zP zM| > 0`, the exponent
is negative for every positive ionic strength and vanishes exactly at `I = 0`;
the coefficient `10 ^ ·` is continuous, so `γ± → 1` as `I → 0`.

极限定律下平均离子活度系数的以 10 为底的对数正是理论卡的指数
`-A |zP zM| √I`。由于 `A > 0`、`|zP zM| > 0`，该指数在每个正离子强度下为负，
且恰在 `I = 0` 处为零；系数 `10 ^ ·` 连续，故 `I → 0` 时 `γ± → 1`。 -/

/-- The base-10 logarithm of the limiting-law mean ionic activity coefficient is
the Debye–Hückel exponent: `log₁₀ γ± = -A |zP zM| √I`.

极限定律下平均离子活度系数的以 10 为底的对数等于 Debye–Hückel 指数：
`log₁₀ γ± = -A |zP zM| √I`。 -/
theorem logb_meanActivityCoefficient (A zP zM I : ℝ) :
    Real.logb 10 (meanActivityCoefficient A zP zM I) =
      -A * |zP * zM| * Real.sqrt I := by
  unfold meanActivityCoefficient
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (10 : ℝ) ≠ 1)]
  rfl

/-- On the physical domain `I ≥ 0` and for `A > 0`, the limiting-law mean ionic
activity coefficient is at most one.

在物理区域 `I ≥ 0` 且 `A > 0` 时，极限定律给出的平均离子活度系数不超过 1。 -/
theorem meanActivityCoefficient_le_one (A zP zM I : ℝ) (hA : 0 < A)
    (hI : 0 ≤ I) :
    meanActivityCoefficient A zP zM I ≤ 1 := by
  have hcoef : 0 ≤ A * |zP * zM| := mul_nonneg hA.le (abs_nonneg _)
  have hsqrt : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have hexp : -A * |zP * zM| * Real.sqrt I ≤ 0 := by nlinarith
  simpa [meanActivityCoefficient, debyeHuckelLogGamma] using
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 10) hexp)

/-- For `A > 0`, nonzero charge numbers and positive ionic strength, the
limiting law predicts strict non-ideality: `γ± < 1`.

对 `A > 0`、非零电荷数与正离子强度，极限定律预言严格非理想性：`γ± < 1`。 -/
theorem meanActivityCoefficient_lt_one (A zP zM I : ℝ) (hA : 0 < A)
    (hz : zP * zM ≠ 0) (hI : 0 < I) :
    meanActivityCoefficient A zP zM I < 1 := by
  have hcoef : 0 < A * |zP * zM| := mul_pos hA (abs_pos.mpr hz)
  have hsqrt : 0 < Real.sqrt I := Real.sqrt_pos.mpr hI
  have hexp : -A * |zP * zM| * Real.sqrt I < 0 := by nlinarith
  simpa [meanActivityCoefficient, debyeHuckelLogGamma] using
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 10) hexp)

/-- The limiting law attains ideality `γ± = 1` exactly at zero ionic strength:
for `A > 0`, nonzero charge numbers and `0 ≤ I`, `γ± = 1 ↔ I = 0`.

极限定律恰在离子强度为零时取到理想性 `γ± = 1`：对 `A > 0`、非零电荷数与
`0 ≤ I`，有 `γ± = 1 ↔ I = 0`。 -/
theorem meanActivityCoefficient_eq_one_iff (A zP zM I : ℝ) (hA : 0 < A)
    (hz : zP * zM ≠ 0) (hI : 0 ≤ I) :
    meanActivityCoefficient A zP zM I = 1 ↔ I = 0 := by
  constructor
  · intro h
    have hx : debyeHuckelLogGamma A zP zM I = 0 := by
      have hlog := congrArg (Real.logb 10) h
      rw [Real.logb_one] at hlog
      unfold meanActivityCoefficient at hlog
      rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 10)
        (by norm_num : (10 : ℝ) ≠ 1)] at hlog
      exact hlog
    have hcoef : A * |zP * zM| ≠ 0 :=
      ne_of_gt (mul_pos hA (abs_pos.mpr hz))
    have hsqrt : Real.sqrt I = 0 := by
      have h2 : A * |zP * zM| * Real.sqrt I = 0 := by
        unfold debyeHuckelLogGamma at hx
        nlinarith [hx]
      exact (mul_eq_zero.mp h2).resolve_left hcoef
    have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
    rw [hsqrt] at hsq
    simpa using hsq.symm
  · intro h
    subst h
    exact meanActivityCoefficient_zero A zP zM

/-- At positive ionic strength the limiting law predicts `γ± ≠ 1`: the
deviation from ideality is strict.

在正离子强度下，极限定律预言 `γ± ≠ 1`：偏离理想性是严格的。 -/
theorem meanActivityCoefficient_ne_one (A zP zM I : ℝ) (hA : 0 < A)
    (hz : zP * zM ≠ 0) (hI : 0 < I) :
    meanActivityCoefficient A zP zM I ≠ 1 := by
  intro h
  have h0 := (meanActivityCoefficient_eq_one_iff A zP zM I hA hz hI.le).mp h
  linarith

/-- `γ± → 1` as `I → 0⁺`: the limiting law recovers ideality at infinite
dilution.

`I → 0⁺` 时 `γ± → 1`：极限定律在无限稀释处回到理想性。 -/
theorem meanActivityCoefficient_tendsto_one (A zP zM : ℝ) :
    Tendsto (fun I : ℝ => meanActivityCoefficient A zP zM I)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : Continuous (fun x : ℝ => (10 : ℝ) ^ x) :=
    Real.continuous_const_rpow (a := 10) (by norm_num)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun I : ℝ => Real.sqrt I) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left hle
    simpa using h
  have hlin : Tendsto (fun I : ℝ => -A * |zP * zM| * Real.sqrt I)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hsqrt.const_mul (-A * |zP * zM|)
    simpa using h
  have h := (hcont.tendsto (0 : ℝ)).comp hlin
  change Tendsto ((fun x : ℝ => (10 : ℝ) ^ x) ∘
    fun I : ℝ => -A * |zP * zM| * Real.sqrt I) (𝓝[>] (0 : ℝ)) (𝓝 1)
  simpa using h

/-- At fixed `A > 0` and nonzero charge numbers, the limiting-law mean ionic
activity coefficient is antitone in the ionic strength on `I ≥ 0`: the
deviation from ideality grows with `I`.

在固定 `A > 0` 与非零电荷数时，极限定律给出的平均离子活度系数在 `I ≥ 0` 上
关于离子强度反单调：偏离理想性随 `I` 增大。 -/
theorem meanActivityCoefficient_antitoneOn (A zP zM : ℝ) (hA : 0 < A)
    (hz : zP * zM ≠ 0) :
    AntitoneOn (fun I : ℝ => meanActivityCoefficient A zP zM I) (Set.Ici 0) := by
  intro x _ y _ hxy
  have hcoef : 0 < A * |zP * zM| := mul_pos hA (abs_pos.mpr hz)
  have hs : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hexp : -A * |zP * zM| * Real.sqrt y ≤
      -A * |zP * zM| * Real.sqrt x := by nlinarith
  simpa [meanActivityCoefficient, debyeHuckelLogGamma] using
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hexp)

/-- `A` is a genuine non-universal parameter: for fixed nonzero charge numbers
and fixed positive ionic strength, the limiting-law `γ±` is strictly decreasing
in `A`.  Hence two solvents or temperatures with different `A` give different
predictions, as the card requires.

`A` 是真正的非普适参数：在固定非零电荷数与固定正离子强度时，极限定律的 `γ±`
关于 `A` 严格递减。因此 `A` 不同的两种溶剂或温度给出不同的预言，符合理论卡的
要求。 -/
theorem meanActivityCoefficient_strictAntiOn_parameter (zP zM I : ℝ)
    (hz : zP * zM ≠ 0) (hI : 0 < I) :
    StrictAntiOn (fun A : ℝ => meanActivityCoefficient A zP zM I) (Set.Ioi 0) := by
  intro A₁ _ A₂ _ hA
  have hk : 0 < |zP * zM| * Real.sqrt I :=
    mul_pos (abs_pos.mpr hz) (Real.sqrt_pos.mpr hI)
  have hexp : -A₂ * |zP * zM| * Real.sqrt I <
      -A₁ * |zP * zM| * Real.sqrt I := by nlinarith
  simpa [meanActivityCoefficient, debyeHuckelLogGamma] using
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) hexp)

end DebyeHuckel
