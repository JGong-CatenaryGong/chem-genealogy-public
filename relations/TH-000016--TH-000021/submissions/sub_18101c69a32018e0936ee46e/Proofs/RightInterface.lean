/-
  INTERFACE COPY (right endpoint) — THEORY TH-000021, Standard Addition
  (标准加入法), version 3.

  Source of this copy:
  * accepted formalization submission: sub_1e0d208cf23cac58c043e375
  * repository path: theories/TH-000021/v3/submissions/sub_1e0d208cf23cac58c043e375
  * repo commit: 84127ad64df1c2e31efc912a613087ec39b6f279
  * accepted module name: `Theory` (manifest.module = Theory)
  * accepted primary declaration: `StandardAddition.two_point_recovery`

  Why a copy: the left endpoint TH-000016 also declares its artifact module as
  `Theory`, so the two accepted modules cannot be imported simultaneously into
  one module tree without a module-name clash. Relation discipline v2 §3
  permits a source-annotated interface copy instead of an import. The
  declarations below are copied verbatim from the accepted artifact, with the
  same names, namespaces, signatures and proofs.

  Copied declarations:
  * definitions: `StandardAddition.totalConcentration`,
    `StandardAddition.responseUnderAddition`, `StandardAddition.decodeSlope`,
    `StandardAddition.decodeIntercept`,
    `StandardAddition.zeroResponseAddition`;
  * statement names: `SlopeRecoveryStatement`,
    `CardInterceptRecoveryStatement`, `CalibrationLineStatement`,
    `ZeroResponseExtrapolationStatement`, `ConcentrationRecoveryStatement`,
    `NontrivialityStatement`;
  * theorems: `distinct_totalConcentration`, `slope_recovery`,
    `card_intercept_recovery`, `calibration_line_agrees`,
    `card_intercept_eq_blank_iff`,
    `zero_response_of_extrapolated_addition`,
    `blank_zero_zero_response_addition`, `concentration_eq_of_zero_response`,
    `nontrivial_witness`, and the card-level statements
    `slopeRecoveryStatement`, `cardInterceptRecoveryStatement`,
    `calibrationLineStatement`, `zeroResponseExtrapolationStatement`,
    `concentrationRecoveryStatement`, `nontrivialityStatement`,
    `two_point_recovery`.

  No proof text is modified. The module header of the accepted artifact
  (`Theory.lean`) only re-exports these modules.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0

noncomputable section

namespace StandardAddition

/-- Total analyte concentration seen by the detector: the unknown concentration
    `c` plus the added amount `x`. Both are bare reals, as in the card. -/
def totalConcentration (c x : ℝ) : ℝ := c + x

/-- Standard-addition response `S(x) = m(c+x)+b`, obtained by evaluating the
    shared-kernel affine response at `totalConcentration c x`. -/
def responseUnderAddition (M : ChemLean.Kernel.AffineResponse) (c x : ℝ) : ℝ :=
  M.response (totalConcentration c x)

/-- Two-point slope decoder: `(y₂ - y₁) / (x₂ - x₁)`. -/
def decodeSlope (x₁ y₁ x₂ y₂ : ℝ) : ℝ := (y₂ - y₁) / (x₂ - x₁)

/-- The card's second decoder output `b = y₁ - m*x₁`.  Its value is proved in
    Proofs.lean to be the response at zero addition, i.e. `m*c + b_blank`;
    this naming distinction is recorded as a premise gap. -/
def decodeIntercept (m x₁ y₁ : ℝ) : ℝ := y₁ - m * x₁

/-- Added amount at which an affine line of slope `m` and zero-addition
    response `β` extrapolates to zero response: `x₀ = -β/m`. -/
def zeroResponseAddition (m β : ℝ) : ℝ := -β / m

/-- Slope decoder recovers the sensitivity for two distinct added amounts. -/
def SlopeRecoveryStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) =
      M.slope

/-- The card's second decoder output `y₁ - m*x₁` equals the response at zero
    addition, i.e. the affine intercept `m*c + b` (not the blank alone). -/
def CardInterceptRecoveryStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    decodeIntercept
        (decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂))
        x₁ (responseUnderAddition M c x₁) =
      M.slope * c + M.intercept

/-- The line built from the two observations reproduces the model response at
    every added amount: `y₁ + m (x - x₁) = S(x)`. -/
def CalibrationLineStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ), x₁ ≠ x₂ →
    ∀ x : ℝ,
      responseUnderAddition M c x₁ +
          decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) *
            (x - x₁) =
        responseUnderAddition M c x

/-- Extrapolating the calibrated line to zero response lands at
    `x₀ = -(m*c + b)/m` when `m ≠ 0`. -/
def ZeroResponseExtrapolationStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (hm : M.slope ≠ 0) (c : ℝ),
    responseUnderAddition M c
        (zeroResponseAddition M.slope (M.slope * c + M.intercept)) = 0

/-- Given a measured zero-response addition `x₀` and a separately known blank,
    the unknown concentration is `c = -x₀ - b/m` when `m ≠ 0`. -/
def ConcentrationRecoveryStatement : Prop :=
  ∀ (M : ChemLean.Kernel.AffineResponse) (hm : M.slope ≠ 0) (c x₀ : ℝ),
    responseUnderAddition M c x₀ = 0 →
      c = -x₀ - M.intercept / M.slope

/-- Non-vacuity: an explicit affine model with two distinct additions and a
    nonzero sensitivity for which both decoder outputs are recovered. -/
def NontrivialityStatement : Prop :=
  ∃ (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ),
    x₁ ≠ x₂ ∧ M.slope ≠ 0 ∧
      decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) =
        M.slope ∧
      decodeIntercept
          (decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂))
          x₁ (responseUnderAddition M c x₁) =
        M.slope * c + M.intercept

/-- Translating by a fixed concentration preserves distinctness of additions. -/
theorem distinct_totalConcentration (c x₁ x₂ : ℝ) (h : x₁ ≠ x₂) :
    totalConcentration c x₁ ≠ totalConcentration c x₂ := by
  intro hEq
  apply h
  exact add_left_cancel hEq

/-- Two-point decoder for the sensitivity: `(y₂-y₁)/(x₂-x₁) = m`.
    Substantive step: reduce to `AffineResponse.two_point_slope` at the two
    total concentrations `c+x₁`, `c+x₂`, then cancel the translation. -/
theorem slope_recovery (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ)
    (h : x₁ ≠ x₂) :
    decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) =
      M.slope := by
  have htotal : totalConcentration c x₁ ≠ totalConcentration c x₂ :=
    distinct_totalConcentration c x₁ x₂ h
  have hk := ChemLean.Kernel.AffineResponse.two_point_slope M
    (x₁ := totalConcentration c x₁) (x₂ := totalConcentration c x₂) htotal
  have hden : totalConcentration c x₂ - totalConcentration c x₁ = x₂ - x₁ := by
    unfold totalConcentration
    ring
  simpa [decodeSlope, responseUnderAddition, hden] using hk

/-- The card's second decoder output equals the zero-addition response
    `m*c + b`; it is not the blank `b` unless `m*c = 0`. -/
theorem card_intercept_recovery (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ)
    (h : x₁ ≠ x₂) :
    decodeIntercept
        (decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂))
        x₁ (responseUnderAddition M c x₁) =
      M.slope * c + M.intercept := by
  have hs := slope_recovery M c x₁ x₂ h
  rw [hs]
  simp [decodeIntercept, responseUnderAddition, totalConcentration,
    ChemLean.Kernel.AffineResponse.response]
  ring

/-- The two-point calibration line agrees with the model at every addition. -/
theorem calibration_line_agrees (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ)
    (h : x₁ ≠ x₂) :
    ∀ x : ℝ,
      responseUnderAddition M c x₁ +
          decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂) *
            (x - x₁) =
        responseUnderAddition M c x := by
  intro x
  have hs := slope_recovery M c x₁ x₂ h
  rw [hs]
  simp [responseUnderAddition, totalConcentration,
    ChemLean.Kernel.AffineResponse.response]
  ring

/-- The card's decoded intercept coincides with the blank exactly when the
    sensitivity or the unknown concentration vanishes. -/
theorem card_intercept_eq_blank_iff (M : ChemLean.Kernel.AffineResponse) (c x₁ x₂ : ℝ)
    (h : x₁ ≠ x₂) :
    decodeIntercept
        (decodeSlope x₁ (responseUnderAddition M c x₁) x₂ (responseUnderAddition M c x₂))
        x₁ (responseUnderAddition M c x₁) = M.intercept ↔
      M.slope = 0 ∨ c = 0 := by
  have hrec := card_intercept_recovery M c x₁ x₂ h
  rw [hrec]
  constructor
  · intro heq
    have hmul : M.slope * c = 0 := by linarith
    exact mul_eq_zero.mp hmul
  · intro hc
    rcases hc with hm | hc
    · simp [hm]
    · simp [hc]

/-- Extrapolated zero-response addition: for `m ≠ 0`,
    `S(-(m*c+b)/m) = 0`. -/
theorem zero_response_of_extrapolated_addition (M : ChemLean.Kernel.AffineResponse)
    (hm : M.slope ≠ 0) (c : ℝ) :
    responseUnderAddition M c
        (zeroResponseAddition M.slope (M.slope * c + M.intercept)) = 0 := by
  simp [responseUnderAddition, totalConcentration, zeroResponseAddition,
    ChemLean.Kernel.AffineResponse.response]
  field_simp [hm]
  all_goals ring

/-- When the blank vanishes, the extrapolated addition is `-c`. -/
theorem blank_zero_zero_response_addition (M : ChemLean.Kernel.AffineResponse)
    (hm : M.slope ≠ 0) (c : ℝ) (hb : M.intercept = 0) :
    zeroResponseAddition M.slope (M.slope * c + M.intercept) = -c := by
  rw [hb]
  simp [zeroResponseAddition]
  field_simp [hm]
  all_goals ring

/-- Concentration recovery from a measured zero-response addition, assuming
    a separately known blank and nonzero sensitivity. -/
theorem concentration_eq_of_zero_response (M : ChemLean.Kernel.AffineResponse)
    (hm : M.slope ≠ 0) (c x₀ : ℝ)
    (hzero : responseUnderAddition M c x₀ = 0) :
    c = -x₀ - M.intercept / M.slope := by
  have h1 : M.slope * (c + x₀) + M.intercept = 0 := by
    simpa [responseUnderAddition, totalConcentration,
      ChemLean.Kernel.AffineResponse.response] using hzero
  field_simp [hm] at h1 ⊢
  linarith

/-- Explicit non-vacuous instance: m=2, b=1, c=3, x₁=0, x₂=2 gives
    y₁=7, y₂=11, decoded slope 2 and decoded intercept 7 = 2*3+1. -/
theorem nontrivial_witness : NontrivialityStatement := by
  let M : ChemLean.Kernel.AffineResponse := { slope := 2, intercept := 1 }
  refine ⟨M, 3, 0, 2, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num [M]
  · norm_num [M, decodeSlope, responseUnderAddition, totalConcentration,
      ChemLean.Kernel.AffineResponse.response]
  · norm_num [M, decodeSlope, decodeIntercept, responseUnderAddition,
      totalConcentration, ChemLean.Kernel.AffineResponse.response]

theorem slopeRecoveryStatement : SlopeRecoveryStatement := by
  intro M c x₁ x₂ h
  exact slope_recovery M c x₁ x₂ h

theorem cardInterceptRecoveryStatement : CardInterceptRecoveryStatement := by
  intro M c x₁ x₂ h
  exact card_intercept_recovery M c x₁ x₂ h

theorem calibrationLineStatement : CalibrationLineStatement := by
  intro M c x₁ x₂ h
  exact calibration_line_agrees M c x₁ x₂ h

theorem zeroResponseExtrapolationStatement : ZeroResponseExtrapolationStatement := by
  intro M hm c
  exact zero_response_of_extrapolated_addition M hm c

theorem concentrationRecoveryStatement : ConcentrationRecoveryStatement := by
  intro M hm c x₀ hzero
  exact concentration_eq_of_zero_response M hm c x₀ hzero

theorem nontrivialityStatement : NontrivialityStatement := nontrivial_witness

/-- Primary result: the card's two-point standard-addition decoder, the
    calibration-line agreement, the zero-response extrapolation, the
    concentration recovery, and a non-vacuous witness. -/
theorem two_point_recovery :
    SlopeRecoveryStatement ∧ CardInterceptRecoveryStatement ∧
      CalibrationLineStatement ∧ ZeroResponseExtrapolationStatement ∧
      ConcentrationRecoveryStatement ∧ NontrivialityStatement := by
  exact ⟨slopeRecoveryStatement, cardInterceptRecoveryStatement,
    calibrationLineStatement, zeroResponseExtrapolationStatement,
    concentrationRecoveryStatement, nontrivialityStatement⟩

end StandardAddition
