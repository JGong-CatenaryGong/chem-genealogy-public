/-
  Theory TH-000016 — External Calibration (外标法)
  Statements module: the card-level primary theorem and the concrete
  non-triviality witnesses.

  Theory Card (statement_zh): 设标准模型响应为 m(c+x)+b，外标模型响应为
  m_ext(c+x)+b_ext，其中 c 为未知浓度、x 为加入量、m 与 m_ext 为灵敏度、
  b 与 b_ext 为空白信号。两者对所有 x 都相等当且仅当 m=m_ext 且 b=b_ext。
  该结论是线性校准的代数可识别性陈述，以相同线性响应形式为前提，不处理
  非线性、漂移或基体效应。

  Theory Card (statement_en): Let a standard model have response m(c+x)+b and
  an external calibration model have response m_ext(c+x)+b_ext, where c is the
  unknown concentration, x is the added amount, m,m_ext are sensitivities, and
  b,b_ext are blank signals. The two responses agree for every x if and only
  if m=m_ext and b=b_ext. This is an algebraic identifiability statement for
  linear calibration; it assumes the same linear response form and does not
  account for nonlinearity, drift, or matrix effects.

  Results:
  * `response_agreement_iff_sensitivity_blank` — the primary (card) theorem:
    for a fixed unknown concentration c, the two affine calibration responses
    agree at every added amount x if and only if the sensitivities and the
    blank signals agree;
  * concrete non-triviality witnesses in `ExternalCalibration.Examples`: two
    structurally distinct `AffineResponse` values (different convention
    records) with the same sensitivity and blank give identical responses;
    a different sensitivity and a different blank are each detected at an
    added amount; and a numerical zero-addition witness shows the blank
    difference explicitly.

  Scope notes: following the card, the statement is purely algebraic and does
  not attempt to model nonlinearity, drift, or matrix effects. The linear
  response form is the shared kernel `AffineResponse`; no physical bridge
  premise is introduced. The use of bare real numbers (no nonnegativity
  constraints) and the absence of unit conversions are recorded in
  `report.json`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ExternalCalibration

open ChemLean.Kernel

/-- 主定理（中文）：固定未知浓度 `c`，标准模型 `M` 与外标模型 `N` 对所有
加入量 `x` 给出相同响应，当且仅当两者的灵敏度（`M.slope = N.slope`）与
空白信号（`M.intercept = N.intercept`）都相等。这正是外标法线性校准设计
的代数可识别性条件；证明由 `x = 0` 与 `x = 1` 两点相减完成，非定义展开。

Primary theorem: for a fixed unknown concentration `c`, the standard model `M`
and the external calibration model `N` give the same response for every added
amount `x` if and only if both their sensitivities (`M.slope = N.slope`) and
their blank signals (`M.intercept = N.intercept`) agree. This is exactly the
algebraic identifiability condition of the external-calibration linear design;
the proof subtracts the equations at `x = 0` and `x = 1` and is not a
definitional unfolding. -/
theorem response_agreement_iff_sensitivity_blank (c : ℝ) (M N : AffineResponse) :
    (∀ x : ℝ, responseUnderAddition M c x = responseUnderAddition N c x) ↔
      M.slope = N.slope ∧ M.intercept = N.intercept :=
  ⟨parameters_eq_of_response_agreement c M N,
   response_agreement_of_parameters_eq c M N⟩

namespace Examples

/-- 标准模型（中文）：灵敏度 `2`、空白信号 `1`，使用 kernel 默认约定记录。

Standard model: sensitivity `2` and blank signal `1`, using the kernel's
default convention record. -/
def standardModel : AffineResponse :=
  { slope := 2, intercept := 1 }

/-- 外标模型（中文）：灵敏度与空白信号与 `standardModel` 相同，但携带不同的
约定记录（符号 `S_ext`、参考态 `external calibration`），因此与
`standardModel` 是不同的结构值。

External model: same sensitivity and blank signal as `standardModel` but a
different convention record (symbol `S_ext`, reference `external calibration`),
so it is a different structure value from `standardModel`. -/
def externalModel : AffineResponse :=
  { slope := 2
    intercept := 1
    convention :=
      { symbol := "S_ext"
        unit := "instrument-units"
        reference := "external calibration" } }

/-- 两个模型作为结构值不相等（中文）：它们的约定符号不同（`S` 与 `S_ext`）。
这说明主定理的结论只要求灵敏度与空白一致，而不要求整个结构相等。

The two models are distinct as structure values: their convention symbols
differ (`S` versus `S_ext`). This shows that the primary theorem's conclusion
requires agreement of sensitivity and blank only, not equality of the whole
structure. -/
theorem standardModel_ne_externalModel : standardModel ≠ externalModel := by
  intro h
  have hsym := congrArg (fun M : AffineResponse => M.convention.symbol) h
  have h' : ("S" : String) = "S_ext" := hsym
  exact absurd h' (by decide)

/-- 非空洞的“反向”实例（中文）：`standardModel` 与 `externalModel` 在
未知浓度 `5` 处对所有加入量给出相同响应。结合
`standardModel_ne_externalModel`，说明主定理的“若参数相等则响应一致”
方向在结构值不同时仍非空洞地成立。

A non-vacuous backward instance: `standardModel` and `externalModel` give the
same response for every added amount at unknown concentration `5`. Together
with `standardModel_ne_externalModel`, this shows that the primary theorem's
"equal parameters imply agreement" direction holds non-vacuously even when
the structure values differ. -/
theorem standard_external_agree :
    ∀ x : ℝ,
      responseUnderAddition standardModel 5 x =
        responseUnderAddition externalModel 5 x :=
  response_agreement_of_parameters_eq 5 standardModel externalModel ⟨rfl, rfl⟩

/-- 高灵敏度模型（中文）：灵敏度 `3`、空白信号 `1`。

High-sensitivity model: sensitivity `3` and blank signal `1`. -/
def highSensitivity : AffineResponse :=
  { slope := 3, intercept := 1 }

/-- 灵敏度确实不同（中文）：`standardModel.slope = 2 ≠ 3 =
highSensitivity.slope`。

The sensitivities indeed differ: `standardModel.slope = 2 ≠ 3 =
highSensitivity.slope`. -/
theorem standard_highSensitivity_slope_ne :
    standardModel.slope ≠ highSensitivity.slope := by
  norm_num [standardModel, highSensitivity]

/-- 灵敏度差异可检测的具体实例（中文）：存在某个加入量使两模型在未知浓度
`0` 处的响应不同；这是主定理正向性的逆否见证。

Concrete detectability of the sensitivity difference: some added amount makes
the two models' responses differ at unknown concentration `0`; this is the
contrapositive witness for the forward direction of the primary theorem. -/
theorem slope_difference_detected :
    ∃ x : ℝ,
      responseUnderAddition standardModel 0 x ≠
        responseUnderAddition highSensitivity 0 x :=
  exists_response_ne_of_slope_ne 0 standardModel highSensitivity
    standard_highSensitivity_slope_ne

/-- 空白偏移模型（中文）：灵敏度 `2`（与 `standardModel` 相同）、空白信号
`4`。

Blank-shifted model: sensitivity `2` (same as `standardModel`) and blank
signal `4`. -/
def shiftedBlank : AffineResponse :=
  { slope := 2, intercept := 4 }

/-- 空白信号确实不同（中文）：`standardModel.intercept = 1 ≠ 4 =
shiftedBlank.intercept`。

The blank signals indeed differ: `standardModel.intercept = 1 ≠ 4 =
shiftedBlank.intercept`. -/
theorem standard_shiftedBlank_intercept_ne :
    standardModel.intercept ≠ shiftedBlank.intercept := by
  norm_num [standardModel, shiftedBlank]

/-- 空白差异可检测的具体实例（中文）：存在某个加入量使两模型在未知浓度
`0` 处的响应不同。

Concrete detectability of the blank difference: some added amount makes the
two models' responses differ at unknown concentration `0`. -/
theorem blank_difference_detected :
    ∃ x : ℝ,
      responseUnderAddition standardModel 0 x ≠
        responseUnderAddition shiftedBlank 0 x :=
  exists_response_ne_of_intercept_ne 0 standardModel shiftedBlank
    standard_shiftedBlank_intercept_ne

/-- 零加入量处的数值见证（中文）：在 `c = 0, x = 0` 处两响应分别为 `1`
与 `4`，确实不同。这把空白信号的可检测性落到一个显式数值上。

Numerical witness at zero addition: at `c = 0, x = 0` the two responses are
`1` and `4`, which indeed differ. This grounds the detectability of the blank
signal in an explicit numerical value. -/
theorem blank_difference_at_zero :
    responseUnderAddition standardModel 0 0 ≠
      responseUnderAddition shiftedBlank 0 0 := by
  norm_num [responseUnderAddition, totalConcentration, AffineResponse.response,
    standardModel, shiftedBlank]

end Examples

end ExternalCalibration
