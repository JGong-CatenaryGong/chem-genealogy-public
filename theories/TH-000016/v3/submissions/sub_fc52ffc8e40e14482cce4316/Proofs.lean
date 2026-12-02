/-
  Theory TH-000016 — External Calibration (外标法)
  Proofs hub module.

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

  `Proofs.Basic` contains the complete real algebra of the identification
  condition (forward and backward directions, the all-concentration variant,
  the contrapositive detectability witnesses, and the operational recovery
  form). This hub module re-exports it; the card-level primary theorem is
  stated in `Statements`.

  No new physical premise is introduced here; the linear-response premise of
  the card is carried by the shared kernel `AffineResponse` structure.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
