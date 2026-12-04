/-
  INTERFACE COPY (left endpoint) — THEORY TH-000016, External Calibration
  (外标法), version 3.

  Source of this copy:
  * accepted formalization submission: sub_fc52ffc8e40e14482cce4316
  * repository path: theories/TH-000016/v3/submissions/sub_fc52ffc8e40e14482cce4316
  * repo commit: aed7ef678106ed07959383f384d7e6febdcb1529
  * accepted module name: `Theory` (manifest.module = Theory)
  * accepted primary declaration:
    `ExternalCalibration.response_agreement_iff_sensitivity_blank`

  Why a copy: the right endpoint TH-000021 also declares its artifact module
  as `Theory`, so the two accepted modules cannot be imported simultaneously
  into one module tree without a module-name clash. Relation discipline v2 §3
  permits a source-annotated interface copy instead of an import. The
  declarations below are copied verbatim from the accepted artifact, with the
  same names, namespaces, signatures and proofs.

  Copied declarations:
  * definitions: `ExternalCalibration.totalConcentration`,
    `ExternalCalibration.responseUnderAddition`;
  * main theorems: `ExternalCalibration.response_agreement_iff_sensitivity_blank`,
    `ExternalCalibration.parameters_eq_of_response_agreement`,
    `ExternalCalibration.response_agreement_of_parameters_eq`,
    `ExternalCalibration.response_agreement_all_concentrations_iff`,
    `ExternalCalibration.exists_response_ne_of_slope_ne`,
    `ExternalCalibration.exists_response_ne_of_intercept_ne`,
    `ExternalCalibration.recover_total_concentration`.

  The accepted artifact also contains concrete example values
  (`ExternalCalibration.Examples.*`); they are not needed by this relation
  analysis and are not copied here. No proof text is modified.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Response
import Mathlib.Tactic.Linarith

namespace ExternalCalibration

open ChemLean.Kernel

/-- 总浓度（中文）：未知浓度 `c` 与加入量 `x` 之和 `c + x`，即仪器响应所
对应的总分析物浓度。Lean 中以实数建模，不作非负性限制。

Total concentration: the unknown concentration `c` plus the added amount `x`,
i.e. `c + x`, the total analyte concentration seen by the instrument. It is
modelled as a real number; no nonnegativity restriction is imposed. -/
def totalConcentration (c x : ℝ) : ℝ := c + x

/-- 加入量 `x` 下的响应（中文）：把仿射校准模型 `M` 在总浓度 `c + x` 处
求值，即 `M.slope * (c + x) + M.intercept`；这里复用 kernel 的
`AffineResponse.response`，`M.slope` 即卡片中的灵敏度，`M.intercept` 即
空白信号。

Response under an addition `x`: evaluate the affine calibration model `M` at
the total concentration `c + x`, i.e. `M.slope * (c + x) + M.intercept`. This
reuses the kernel's `AffineResponse.response`; `M.slope` is the card's
sensitivity and `M.intercept` is the card's blank signal. -/
def responseUnderAddition (M : AffineResponse) (c x : ℝ) : ℝ :=
  M.response (totalConcentration c x)

/-- 展开式（中文）：加入量 `x` 下的响应展开为卡片的仿射形式
`M.slope * (c + x) + M.intercept`。

Unfolding: the response under an addition `x` is exactly the card's affine
form `M.slope * (c + x) + M.intercept`. -/
theorem responseUnderAddition_eq_affine (M : AffineResponse) (c x : ℝ) :
    responseUnderAddition M c x = M.slope * (c + x) + M.intercept := by
  simp [responseUnderAddition, totalConcentration, AffineResponse.response]

/-- 正向（中文）：若标准模型与外标模型对所有加入量 `x` 给出相同响应，则
两者的灵敏度相等且空白信号相等。证明只取 `x = 0` 与 `x = 1` 两点：两式
相减消去空白信号得到灵敏度相等，再回代得到空白信号相等。

Forward (only-if): if the standard and external models give the same response
for every added amount `x`, then their sensitivities are equal and their blank
signals are equal. The proof uses only the two additions `x = 0` and `x = 1`:
subtracting the two equations cancels the blank signals and yields equal
sensitivities; substituting back yields equal blank signals. -/
theorem parameters_eq_of_response_agreement (c : ℝ) (M N : AffineResponse)
    (h : ∀ x : ℝ, responseUnderAddition M c x = responseUnderAddition N c x) :
    M.slope = N.slope ∧ M.intercept = N.intercept := by
  have h0 : M.slope * c + M.intercept = N.slope * c + N.intercept := by
    simpa [responseUnderAddition, totalConcentration, AffineResponse.response] using h 0
  have h1 : M.slope * (c + 1) + M.intercept = N.slope * (c + 1) + N.intercept := by
    simpa [responseUnderAddition, totalConcentration, AffineResponse.response] using h 1
  have hs : M.slope = N.slope := by
    nlinarith [h0, h1]
  refine ⟨hs, ?_⟩
  rw [hs] at h0
  linarith

/-- 反向（中文）：若两模型的灵敏度相等且空白信号相等，则它们对每个加入量
`x` 给出相同响应。该方向是定义级恒等式的逐点重写。

Backward (if): if the two models have equal sensitivities and equal blank
signals, then they give the same response for every added amount `x`. This
direction is a pointwise rewriting of the defining affine expression. -/
theorem response_agreement_of_parameters_eq (c : ℝ) (M N : AffineResponse)
    (h : M.slope = N.slope ∧ M.intercept = N.intercept) :
    ∀ x : ℝ, responseUnderAddition M c x = responseUnderAddition N c x := by
  obtain ⟨hs, hb⟩ := h
  intro x
  simp [responseUnderAddition, totalConcentration, AffineResponse.response, hs, hb]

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

/-- 全浓度版本（中文）：两模型对所有未知浓度 `c` 与所有加入量 `x` 都给出
相同响应，当且仅当灵敏度与空白信号都相等。正向只需取 `c = 0` 即化归为
逐点版本。

All-concentration variant: the two models agree for every unknown
concentration `c` and every added amount `x` if and only if both the
sensitivities and the blank signals agree. The forward direction reduces to
the pointwise theorem by taking `c = 0`. -/
theorem response_agreement_all_concentrations_iff (M N : AffineResponse) :
    (∀ c x : ℝ, responseUnderAddition M c x = responseUnderAddition N c x) ↔
      M.slope = N.slope ∧ M.intercept = N.intercept := by
  constructor
  · intro h
    exact parameters_eq_of_response_agreement 0 M N (fun x => h 0 x)
  · intro h c x
    exact response_agreement_of_parameters_eq c M N h x

/-- 灵敏度差异可检测（中文）：若两模型的灵敏度不同，则存在某个加入量使
两者的响应不同。这是正向定理的逆否形式，说明识别条件不是空洞的。

Sensitivity differences are detectable: if the two sensitivities differ, then
some added amount produces different responses. This is the contrapositive of
the forward theorem and shows the identification condition has content. -/
theorem exists_response_ne_of_slope_ne (c : ℝ) (M N : AffineResponse)
    (h : M.slope ≠ N.slope) :
    ∃ x : ℝ, responseUnderAddition M c x ≠ responseUnderAddition N c x := by
  by_contra hcon
  push Not at hcon
  exact h (parameters_eq_of_response_agreement c M N hcon).1

/-- 空白信号差异可检测（中文）：若两模型的空白信号不同，则存在某个加入量
使两者的响应不同。这同样是正向定理的逆否形式。

Blank-signal differences are detectable: if the two blank signals differ, then
some added amount produces different responses. This is again the
contrapositive of the forward theorem. -/
theorem exists_response_ne_of_intercept_ne (c : ℝ) (M N : AffineResponse)
    (h : M.intercept ≠ N.intercept) :
    ∃ x : ℝ, responseUnderAddition M c x ≠ responseUnderAddition N c x := by
  by_contra hcon
  push Not at hcon
  exact h (parameters_eq_of_response_agreement c M N hcon).2

/-- 操作形式（中文）：在灵敏度非零时，由模型生成的响应可反解出总浓度
`c + x`。这是 kernel 定理 `AffineResponse.recover_input` 在总浓度处的
直接实例，说明“相同灵敏度与空白”在操作层面给出相同的浓度读数。

Operational form: when the sensitivity is nonzero, a model-generated response
decodes back to its total concentration `c + x`. This is a direct instance of
the kernel theorem `AffineResponse.recover_input` at the total concentration,
showing that equal sensitivity and blank yield the same decoded concentration. -/
theorem recover_total_concentration (M : AffineResponse) (hm : M.slope ≠ 0)
    (c x : ℝ) :
    (responseUnderAddition M c x - M.intercept) / M.slope = c + x := by
  unfold responseUnderAddition totalConcentration
  exact AffineResponse.recover_input M hm (c + x)

end ExternalCalibration
