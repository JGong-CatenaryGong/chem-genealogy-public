/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — concrete examples / 具体实例模块.

  【中文】本模块给出主定理的具体实例与非平凡性检查：
  * `speciation_witness`：`C_a = K_a = h = 1` 时
    `[A⁻] = [HA] = 1/2`；
  * `hOfPH_zero`：`pH = 0` 对应 `h = 1`；
  * `bufferIndex_value_at_one`：`C_a = K_a = 1, K_w = 10⁻¹⁴, h = 1`
    时 `β` 的显式值；
  * `bufferIndex_witness_pos`：该实例的 `β > 0`；
  * `bufferIndex_derivative_witness`：主定理在 `p = 0` 的实例，
    即 `d/dp b(h(p))|₀ = β(1)`。

  这些检查不是定义展开，而是对主定理和物种分布公式的具体数值代入。

  【English】This module gives concrete instances and non-triviality checks
  for the main theorems:
  * `speciation_witness`: when `C_a = K_a = h = 1`,
    `[A⁻] = [HA] = 1/2`;
  * `hOfPH_zero`: `pH = 0` corresponds to `h = 1`;
  * `bufferIndex_value_at_one`: the explicit value of `β` for
    `C_a = K_a = 1, K_w = 10⁻¹⁴, h = 1`;
  * `bufferIndex_witness_pos`: `β > 0` in that instance;
  * `bufferIndex_derivative_witness`: the `p = 0` instance of the primary
    theorem, `d/dp b(h(p))|₀ = β(1)`.

  These checks are concrete numerical substitutions into the main theorems
  and speciation formulas, not definitional unfoldings.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Statements
import Mathlib.Tactic.NormNum

namespace BUFFER

noncomputable section

/-- 【中文】物种分布的具体实例：`C_a = K_a = h = 1` 时
`[A⁻] = [HA] = 1/2`。

[English] Concrete speciation instance: for `C_a = K_a = h = 1`,
`[A⁻] = [HA] = 1/2`. -/
theorem speciation_witness :
    anionConc 1 1 1 = (1 : ℝ) / 2 ∧ acidConc 1 1 1 = (1 : ℝ) / 2 := by
  constructor <;> norm_num [anionConc, acidConc]

/-- 【中文】`pH = 0` 对应 `h = 1`。

[English] `pH = 0` corresponds to `h = 1`. -/
theorem hOfPH_zero : hOfPH 0 = 1 := by
  unfold hOfPH standardConcentration
  simp

/-- 【中文】具体缓冲指数的显式值：
`β(1) = ln10 · (1/4 + 1 + 10⁻¹⁴)`，其中 `C_a = K_a = 1, K_w = 10⁻¹⁴`。

[English] Explicit buffer-index value:
`β(1) = ln10 · (1/4 + 1 + 10⁻¹⁴)` for
`C_a = K_a = 1, K_w = 10⁻¹⁴`. -/
theorem bufferIndex_value_at_one :
    bufferIndex 1 1 ((1 : ℝ) / 100000000000000) 1 =
      logTen * ((1 : ℝ) / 4 + 1 + 1 / 100000000000000) := by
  unfold bufferIndex acidTerm waterTerm
  norm_num

/-- 【中文】具体实例中 `β > 0`。

[English] `β > 0` in the concrete instance. -/
theorem bufferIndex_witness_pos :
    0 < bufferIndex 1 1 ((1 : ℝ) / 100000000000000) 1 := by
  exact bufferIndex_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- 【中文】主定理在 `p = 0` 的具体实例：
`d/dp b(h(p))|₀ = β(1)`。

[English] The `p = 0` instance of the primary theorem:
`d/dp b(h(p))|₀ = β(1)`. -/
theorem bufferIndex_derivative_witness :
    deriv (fun p : ℝ => strongBaseConc 1 1 ((1 : ℝ) / 100000000000000) (hOfPH p)) 0 =
      bufferIndex 1 1 ((1 : ℝ) / 100000000000000) 1 := by
  simpa [hOfPH_zero] using
    bufferIndex_derivative 1 1 ((1 : ℝ) / 100000000000000) 0
      (by norm_num) (by norm_num) (by norm_num)

end

end BUFFER
