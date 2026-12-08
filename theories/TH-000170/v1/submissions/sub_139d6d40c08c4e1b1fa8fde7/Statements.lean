/-
  TH-000170 — Debye–Hückel Limiting Law and Ionic Strength
  Statements module.

  This module states the card-level results in the card's own orientation and
  provides concrete witnesses showing that the hypotheses are simultaneously
  satisfiable and that the formulas are not vacuous.

  * `debyeHuckel_limiting_law` is the capstone.  For a completely dissociated
    binary strong electrolyte with cationic stoichiometric number `νP > 0`,
    anionic stoichiometric number `νM > 0`, charge numbers `zP > 0`, `zM < 0`,
    salt molality `m ≥ 0`, electroneutrality `νP zP + νM zM = 0`, and a
    solvent/temperature coefficient `A > 0`, it states both

        I = ½ m (νP + νM) |zP zM|

      and the limiting-law prediction

        log₁₀ γ± = -A |zP zM| √(½ m (νP + νM) |zP zM|).

  * `witness_NaCl_*` instantiate the model at a 1:1 strong electrolyte
    (`A = 1`, `νP = νM = 1`, `zP = 1`, `zM = -1`, `m = 1`), obtaining
    `I = 1` and `log₁₀ γ± = -1`.
  * `witness_CaCl2_*` instantiate it at a 2:1 strong electrolyte
    (`A = 1`, `νP = 1`, `νM = 2`, `zP = 2`, `zM = -1`, `m = 1`), obtaining
    `I = 3` and `log₁₀ γ± = -2√3`.

  These witnesses are the non-vacuity checks: the hypothesis set is satisfiable
  and the capstone evaluates to concrete, nonzero numbers that depend on the
  charge numbers through the ionic strength.

  理论卡 TH-000170 —— Debye–Hückel 极限定律与离子强度，陈述模块。

  本模块按理论卡自身的方向陈述卡片级结论，并给出具体见证，说明假设可同时满足、
  公式非空。

  * `debyeHuckel_limiting_law` 是总定理。对完全解离的二元强电解质：阳离子
    化学计量数 `νP > 0`、阴离子化学计量数 `νM > 0`、电荷数 `zP > 0`、`zM < 0`、
    盐的质量摩尔浓度 `m ≥ 0`、电中性 `νP zP + νM zM = 0`，以及依赖溶剂/温度的
    系数 `A > 0`，它同时陈述

        I = ½ m (νP + νM) |zP zM|

      与极限定律的预言

        log₁₀ γ± = -A |zP zM| √(½ m (νP + νM) |zP zM|)。

  * `witness_NaCl_*` 在 1:1 强电解质处实例化模型
    （`A = 1`、`νP = νM = 1`、`zP = 1`、`zM = -1`、`m = 1`），得到
    `I = 1` 与 `log₁₀ γ± = -1`。
  * `witness_CaCl2_*` 在 2:1 强电解质处实例化模型
    （`A = 1`、`νP = 1`、`νM = 2`、`zP = 2`、`zM = -1`、`m = 1`），得到
    `I = 3` 与 `log₁₀ γ± = -2√3`。

  这些见证是非空性检查：假设集可满足，总定理求值为具体非零数值，且这些数值通过
  离子强度依赖于电荷数。
-/
import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace DebyeHuckel

open scoped BigOperators

/-- **Debye–Hückel limiting law and ionic strength (card form).**

For a completely dissociated binary strong electrolyte with cationic
stoichiometric number `νP > 0`, anionic stoichiometric number `νM > 0`, charge
numbers `zP > 0` and `zM < 0`, salt molality `m ≥ 0`, electroneutrality
`νP zP + νM zM = 0`, and a solvent- and temperature-dependent coefficient
`A > 0`:

* the ionic strength is `I = ½ m (νP + νM) |zP zM|`, i.e. `I` is linear in the
  salt molality and quadratic in the charge numbers;
* the mean ionic activity coefficient satisfies
  `log₁₀ γ± = -A |zP zM| √I`, the limiting-law prediction, which approaches
  `0` as `I → 0` (so `γ± → 1`).

No ion pairing, specific-ion effect or extended (higher-ionic-strength) form is
included: the card restricts the law to the dilute strong-electrolyte regime.

**Debye–Hückel 极限定律与离子强度（理论卡形式）。**

对完全解离的二元强电解质：阳离子化学计量数 `νP > 0`、阴离子化学计量数
`νM > 0`、电荷数 `zP > 0` 与 `zM < 0`、盐的质量摩尔浓度 `m ≥ 0`、电中性
`νP zP + νM zM = 0`，以及依赖溶剂与温度的系数 `A > 0`：

* 离子强度为 `I = ½ m (νP + νM) |zP zM|`，即 `I` 关于盐的质量摩尔浓度线性、
  关于电荷数二次；
* 平均离子活度系数满足 `log₁₀ γ± = -A |zP zM| √I`，即极限定律的预言；当
  `I → 0` 时该指数趋于 `0`（故 `γ± → 1`）。

不包含离子缔合、特定离子效应或更高离子强度下的扩展形式：理论卡把该定律限制在
稀的强电解质区域。 -/
theorem debyeHuckel_limiting_law (A νP νM zP zM m : ℝ)
    (hA : 0 < A) (hνP : 0 < νP) (hνM : 0 < νM)
    (hzP : 0 < zP) (hzM : zM < 0) (hm : 0 ≤ m)
    (hElec : νP * zP + νM * zM = 0) :
    ionicStrength (binaryMolality νP νM m) (binaryCharge zP zM) =
        (1 / 2) * m * (νP + νM) * |zP * zM| ∧
      Real.logb 10 (meanActivityCoefficient A zP zM
          (ionicStrength (binaryMolality νP νM m) (binaryCharge zP zM))) =
        -A * |zP * zM| *
          Real.sqrt ((1 / 2) * m * (νP + νM) * |zP * zM|) := by
  have hI : ionicStrength (binaryMolality νP νM m) (binaryCharge zP zM) =
      (1 / 2) * m * (νP + νM) * |zP * zM| :=
    ionicStrength_binary_salt (νP := νP) (νM := νM) (zP := zP) (zM := zM)
      (m := m) hElec hzP hzM
  constructor
  · exact hI
  · calc
      Real.logb 10 (meanActivityCoefficient A zP zM
          (ionicStrength (binaryMolality νP νM m) (binaryCharge zP zM)))
          = -A * |zP * zM| *
              Real.sqrt (ionicStrength (binaryMolality νP νM m)
                (binaryCharge zP zM)) :=
            logb_meanActivityCoefficient A zP zM _
      _ = -A * |zP * zM| *
              Real.sqrt ((1 / 2) * m * (νP + νM) * |zP * zM|) := by
            rw [hI]

/-! ### Concrete witnesses

The witnesses instantiate the capstone at explicit salts.  They show that the
hypotheses are simultaneously satisfiable and that the predicted ionic strength
and logarithm are concrete numbers.

具体见证在显式盐处实例化总定理。它们说明假设可同时满足，且所预言的离子强度与
对数是具体数值。 -/

/-- The ionic strength of the 1:1 witness salt (`νP = νM = 1`, `zP = 1`,
`zM = -1`, `m = 1`) is `1`.

1:1 见证盐（`νP = νM = 1`、`zP = 1`、`zM = -1`、`m = 1`）的离子强度为 `1`。 -/
theorem witness_NaCl_ionicStrength :
    ionicStrength (binaryMolality 1 1 1) (binaryCharge 1 (-1)) = 1 := by
  rw [ionicStrength_binary]
  norm_num

/-- The limiting-law logarithm of the 1:1 witness salt at `A = 1` is `-1`.

1:1 见证盐在 `A = 1` 时的极限定律对数为 `-1`。 -/
theorem witness_NaCl_logGamma :
    Real.logb 10 (meanActivityCoefficient 1 1 (-1)
      (ionicStrength (binaryMolality 1 1 1) (binaryCharge 1 (-1)))) = -1 := by
  rw [logb_meanActivityCoefficient, witness_NaCl_ionicStrength]
  norm_num

/-- The limiting-law coefficient of the 1:1 witness at `A = 1` and `I = 1` is
`γ± = 10⁻¹ = 1/10`.

1:1 见证盐在 `A = 1`、`I = 1` 时的极限定律系数为 `γ± = 10⁻¹ = 1/10`。 -/
theorem witness_NaCl_gamma :
    meanActivityCoefficient 1 1 (-1) 1 = 1 / 10 := by
  unfold meanActivityCoefficient debyeHuckelLogGamma
  norm_num

/-- The capstone evaluated at the 1:1 witness: `I = 1` and `log₁₀ γ± = -1`.

总定理在 1:1 见证处的求值：`I = 1` 且 `log₁₀ γ± = -1`。 -/
theorem witness_NaCl_main :
    ionicStrength (binaryMolality 1 1 1) (binaryCharge 1 (-1)) = 1 ∧
      Real.logb 10 (meanActivityCoefficient 1 1 (-1)
        (ionicStrength (binaryMolality 1 1 1) (binaryCharge 1 (-1)))) = -1 := by
  have h := debyeHuckel_limiting_law (A := 1) (νP := 1) (νM := 1)
    (zP := 1) (zM := -1) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor
  · have h1 := h.1
    norm_num at h1
    exact h1
  · calc
      Real.logb 10 (meanActivityCoefficient 1 1 (-1)
          (ionicStrength (binaryMolality 1 1 1) (binaryCharge 1 (-1))))
          = -1 * |1 * (-1)| *
              Real.sqrt (ionicStrength (binaryMolality 1 1 1) (binaryCharge 1 (-1))) :=
            logb_meanActivityCoefficient 1 1 (-1) _
      _ = -1 * |1 * (-1)| * Real.sqrt 1 := by rw [witness_NaCl_ionicStrength]
      _ = -1 := by norm_num

/-- The ionic strength of the 2:1 witness salt (`νP = 1`, `νM = 2`, `zP = 2`,
`zM = -1`, `m = 1`) is `3`.

2:1 见证盐（`νP = 1`、`νM = 2`、`zP = 2`、`zM = -1`、`m = 1`）的离子强度为
`3`。 -/
theorem witness_CaCl2_ionicStrength :
    ionicStrength (binaryMolality 1 2 1) (binaryCharge 2 (-1)) = 3 := by
  rw [ionicStrength_binary]
  norm_num

/-- The limiting-law logarithm of the 2:1 witness salt at `A = 1` is `-2√3`.

2:1 见证盐在 `A = 1` 时的极限定律对数为 `-2√3`。 -/
theorem witness_CaCl2_logGamma :
    Real.logb 10 (meanActivityCoefficient 1 2 (-1)
      (ionicStrength (binaryMolality 1 2 1) (binaryCharge 2 (-1)))) =
        -2 * Real.sqrt 3 := by
  rw [logb_meanActivityCoefficient, witness_CaCl2_ionicStrength]
  norm_num

/-- The capstone evaluated at the 2:1 witness: `I = 3` and `log₁₀ γ± = -2√3`.

总定理在 2:1 见证处的求值：`I = 3` 且 `log₁₀ γ± = -2√3`。 -/
theorem witness_CaCl2_main :
    ionicStrength (binaryMolality 1 2 1) (binaryCharge 2 (-1)) = 3 ∧
      Real.logb 10 (meanActivityCoefficient 1 2 (-1)
        (ionicStrength (binaryMolality 1 2 1) (binaryCharge 2 (-1)))) =
          -2 * Real.sqrt 3 := by
  have h := debyeHuckel_limiting_law (A := 1) (νP := 1) (νM := 2)
    (zP := 2) (zM := -1) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  constructor
  · have h1 := h.1
    norm_num at h1
    exact h1
  · calc
      Real.logb 10 (meanActivityCoefficient 1 2 (-1)
          (ionicStrength (binaryMolality 1 2 1) (binaryCharge 2 (-1))))
          = -1 * |2 * (-1)| *
              Real.sqrt (ionicStrength (binaryMolality 1 2 1) (binaryCharge 2 (-1))) :=
            logb_meanActivityCoefficient 1 2 (-1) _
      _ = -1 * |2 * (-1)| * Real.sqrt 3 := by rw [witness_CaCl2_ionicStrength]
      _ = -2 * Real.sqrt 3 := by norm_num

end DebyeHuckel
