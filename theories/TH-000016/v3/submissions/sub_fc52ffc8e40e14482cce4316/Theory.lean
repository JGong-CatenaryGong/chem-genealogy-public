/-
  Theory TH-000016 — External Calibration (外标法)
  Root module of the formalization artifact.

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

  Module layout:
  * `Definitions` — `totalConcentration c x = c + x` and
    `responseUnderAddition M c x = M.response (c + x)`, naming the total
    concentration and the response of a shared kernel `AffineResponse` model
    under an addition; the card's m, m_ext, b, b_ext are the models' `slope`
    and `intercept` fields;
  * `Proofs.Basic` — the real algebra: the affine unfolding, the forward
    (only-if) and backward (if) directions of the identification condition,
    the all-concentration variant, contrapositive detectability witnesses for
    slopes and intercepts, and the operational recovery form;
  * `Proofs` — the proof hub re-exporting `Proofs.Basic`;
  * `Statements` — the card-level primary theorem
    `response_agreement_iff_sensitivity_blank` and the concrete
    non-triviality witnesses of `ExternalCalibration.Examples`.

  Scope notes: the statement is purely algebraic and follows the card exactly:
  two affine responses agree for every added amount iff both the sensitivities
  and the blank signals agree. The linear response form is the shared kernel
  `AffineResponse`; no physical bridge premise is introduced. Following the
  card, no nonlinearity, drift, or matrix effect is modelled, and no
  positivity/nonnegativity of concentrations is assumed. These scope choices
  are recorded in `report.json`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only minimal Mathlib modules are imported through the kernel module
  `ChemLean.Kernel.Response`; the umbrella `Mathlib` module is deliberately
  avoided. The artifact contains no forbidden placeholder, no custom foundational
  declaration, and no declaration outside the kernel's safety discipline.
-/
import Statements
