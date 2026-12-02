/-
  Proofs.lean -- substantive proofs for TH-000021 (Standard Addition).
  Every extra hypothesis (distinct additions, nonzero sensitivity, known blank)
  is explicit in the statement and is reported in report.json `premise_gaps`.
-/
import Statements

set_option maxHeartbeats 0

noncomputable section

namespace StandardAddition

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

end StandardAddition
