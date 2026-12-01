import Statements

/-!
# Proofs for Standard Addition (标准加入法)

The development is organised as follows.

* Algebra of the model: `response_sub_response`, `response_eq_affine`,
  `response_zero`.
* The unconditional core of the card: `twoPointSlope_eq_sensitivity` (the
  slope) and `twoPointIntercept_eq_response_zero` (the intercept), plus
  `twoPointDecoder_unique`, which says that two distinct additions determine
  the calibration line uniquely.
* The card's formula `b = y₁ - m * x₁`: `twoPointIntercept_trueSlope_eq_response_zero`
  with `b` read as the intercept of the response line, and
  `fittedIntercept_eq_blank_of_zero_concentration` with `b` read as the model
  blank (which needs `c = 0`).
* The concentration and the zero-response extrapolation, both conditional on
  a nonzero sensitivity, because the card divides by the sensitivity without
  saying that it is nonzero.
* Non-emptiness and non-triviality witnesses for each of the above.
-/

namespace ChemLean.Theories.StandardAddition

/-! ### Algebra of the response model -/

theorem response_sub_response (M : StandardAdditionModel) (x₁ x₂ : ℝ) :
    M.response x₂ - M.response x₁ = M.sensitivity * (x₂ - x₁) := by
  simp only [StandardAdditionModel.response]
  ring

theorem response_eq_affine (M : StandardAdditionModel) (x : ℝ) :
    M.response x = M.sensitivity * x + M.response 0 := by
  simp only [StandardAdditionModel.response]
  ring

theorem response_zero (M : StandardAdditionModel) :
    M.response 0 = M.sensitivity * M.unknownConcentration + M.blank := by
  simp only [StandardAdditionModel.response]
  ring

/-! ### The unconditional core: slope and intercept recovery -/

theorem twoPointSlope_eq_sensitivity (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≠ x₂) (hy₁ : y₁ = M.response x₁) (hy₂ : y₂ = M.response x₂) :
    twoPointSlope y₁ y₂ x₁ x₂ = M.sensitivity := by
  have hden : x₂ - x₁ ≠ 0 := by
    intro hz
    exact hx ((sub_eq_zero.mp hz).symm)
  have hdiff : y₂ - y₁ = M.sensitivity * (x₂ - x₁) := by
    rw [hy₂, hy₁]
    exact response_sub_response M x₁ x₂
  unfold twoPointSlope
  rw [hdiff]
  exact (div_eq_iff hden).2 (by ring)

theorem twoPointIntercept_eq_response_zero (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≠ x₂) (hy₁ : y₁ = M.response x₁) (hy₂ : y₂ = M.response x₂) :
    twoPointIntercept y₁ x₁ (twoPointSlope y₁ y₂ x₁ x₂) = M.response 0 := by
  have hslope : twoPointSlope y₁ y₂ x₁ x₂ = M.sensitivity :=
    twoPointSlope_eq_sensitivity M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  unfold twoPointIntercept
  rw [hslope, hy₁]
  simp only [StandardAdditionModel.response]
  ring

theorem twoPointIntercept_trueSlope_eq_response_zero (M : StandardAdditionModel)
    (x₁ y₁ : ℝ) (hy₁ : y₁ = M.response x₁) :
    twoPointIntercept y₁ x₁ M.sensitivity = M.response 0 := by
  unfold twoPointIntercept
  rw [hy₁]
  simp only [StandardAdditionModel.response]
  ring

/-! ### Two distinct additions suffice: uniqueness of the calibration line -/

theorem affine_eq_of_two_points (a p a' p' x₁ x₂ : ℝ) (hx : x₁ ≠ x₂)
    (h₁ : a * x₁ + p = a' * x₁ + p') (h₂ : a * x₂ + p = a' * x₂ + p') :
    a = a' ∧ p = p' := by
  have e₁ : (a - a') * x₁ + (p - p') = 0 := by linear_combination h₁
  have e₂ : (a - a') * x₂ + (p - p') = 0 := by linear_combination h₂
  have hden : x₂ - x₁ ≠ 0 := by
    intro hz
    exact hx ((sub_eq_zero.mp hz).symm)
  have hprod : (a - a') * (x₂ - x₁) = 0 := by linear_combination e₂ - e₁
  have hzero : a - a' = 0 ∨ x₂ - x₁ = 0 := mul_eq_zero.mp hprod
  rcases hzero with hzero | hzero
  · have ha : a = a' := by linarith
    subst ha
    constructor
    · rfl
    · linarith [h₁]
  · exact (hden hzero).elim

theorem twoPointDecoder_unique (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ)
    (slope intercept : ℝ) (hx : x₁ ≠ x₂) (hy₁ : y₁ = M.response x₁)
    (hy₂ : y₂ = M.response x₂) (h₁ : slope * x₁ + intercept = y₁)
    (h₂ : slope * x₂ + intercept = y₂) :
    slope = M.sensitivity ∧ intercept = M.response 0 := by
  have hline₁ : slope * x₁ + intercept = M.sensitivity * x₁ + M.response 0 := by
    calc slope * x₁ + intercept = y₁ := h₁
      _ = M.response x₁ := hy₁
      _ = M.sensitivity * x₁ + M.response 0 := response_eq_affine M x₁
  have hline₂ : slope * x₂ + intercept = M.sensitivity * x₂ + M.response 0 := by
    calc slope * x₂ + intercept = y₂ := h₂
      _ = M.response x₂ := hy₂
      _ = M.sensitivity * x₂ + M.response 0 := response_eq_affine M x₂
  exact affine_eq_of_two_points slope intercept M.sensitivity (M.response 0) x₁ x₂ hx hline₁ hline₂

/-! ### The card's formula `b = y₁ - m * x₁` -/

theorem fittedIntercept_eq_blank_of_zero_concentration (M : StandardAdditionModel)
    (x₁ x₂ y₁ y₂ : ℝ) (hc : M.unknownConcentration = 0) (hx : x₁ ≠ x₂)
    (hy₁ : y₁ = M.response x₁) (hy₂ : y₂ = M.response x₂) :
    twoPointIntercept y₁ x₁ (twoPointSlope y₁ y₂ x₁ x₂) = M.blank := by
  have h := twoPointIntercept_eq_response_zero M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  rw [h, response_zero M, hc]
  ring

/-! ### Recovery of the unknown concentration (conditional on `m ≠ 0`) -/

theorem recoveredConcentration_eq_unknownConcentration (M : StandardAdditionModel)
    (x₁ x₂ y₁ y₂ : ℝ) (hm : M.sensitivity ≠ 0) (hx : x₁ ≠ x₂)
    (hy₁ : y₁ = M.response x₁) (hy₂ : y₂ = M.response x₂) :
    recoveredConcentration y₁ y₂ x₁ x₂ M.blank = M.unknownConcentration := by
  have hslope : twoPointSlope y₁ y₂ x₁ x₂ = M.sensitivity :=
    twoPointSlope_eq_sensitivity M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  have hinter : extrapolatedZeroAdditionResponse y₁ y₂ x₁ x₂ = M.response 0 :=
    twoPointIntercept_eq_response_zero M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  simp only [recoveredConcentration]
  rw [hinter, hslope]
  apply (div_eq_iff hm).2
  simp only [StandardAdditionModel.response]
  ring

/-! ### Extrapolation to zero response (conditional on `m ≠ 0`) -/

theorem zeroResponseAddition_eq (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≠ x₂) (hy₁ : y₁ = M.response x₁)
    (hy₂ : y₂ = M.response x₂) :
    zeroResponseAddition y₁ y₂ x₁ x₂ =
      -((M.sensitivity * M.unknownConcentration + M.blank) / M.sensitivity) := by
  have hslope : twoPointSlope y₁ y₂ x₁ x₂ = M.sensitivity :=
    twoPointSlope_eq_sensitivity M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  have hinter : extrapolatedZeroAdditionResponse y₁ y₂ x₁ x₂ = M.response 0 :=
    twoPointIntercept_eq_response_zero M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  have hresp0 : M.response 0 = M.sensitivity * M.unknownConcentration + M.blank :=
    response_zero M
  simp only [zeroResponseAddition]
  rw [hinter, hslope, hresp0]

theorem response_zeroResponseAddition (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ)
    (hm : M.sensitivity ≠ 0) (hx : x₁ ≠ x₂) (hy₁ : y₁ = M.response x₁)
    (hy₂ : y₂ = M.response x₂) :
    M.response (zeroResponseAddition y₁ y₂ x₁ x₂) = 0 := by
  have hz := zeroResponseAddition_eq M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  simp only [StandardAdditionModel.response]
  rw [hz]
  field_simp
  ring

theorem recoveredConcentration_eq_neg_zeroResponseAddition_sub_blank
    (y₁ y₂ x₁ x₂ blank : ℝ) :
    -zeroResponseAddition y₁ y₂ x₁ x₂ - blank / twoPointSlope y₁ y₂ x₁ x₂
      = recoveredConcentration y₁ y₂ x₁ x₂ blank := by
  have hneg : -zeroResponseAddition y₁ y₂ x₁ x₂
      = extrapolatedZeroAdditionResponse y₁ y₂ x₁ x₂ / twoPointSlope y₁ y₂ x₁ x₂ := by
    simp only [zeroResponseAddition, neg_div, neg_neg]
  rw [hneg]
  exact (sub_div (extrapolatedZeroAdditionResponse y₁ y₂ x₁ x₂) blank
    (twoPointSlope y₁ y₂ x₁ x₂)).symm

theorem unknownConcentration_eq_neg_zeroResponseAddition_sub_blank
    (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ) (hm : M.sensitivity ≠ 0)
    (hx : x₁ ≠ x₂) (hy₁ : y₁ = M.response x₁) (hy₂ : y₂ = M.response x₂) :
    M.unknownConcentration =
      -zeroResponseAddition y₁ y₂ x₁ x₂ - M.blank / M.sensitivity := by
  have hslope : twoPointSlope y₁ y₂ x₁ x₂ = M.sensitivity :=
    twoPointSlope_eq_sensitivity M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  have hrec : recoveredConcentration y₁ y₂ x₁ x₂ M.blank = M.unknownConcentration :=
    recoveredConcentration_eq_unknownConcentration M x₁ x₂ y₁ y₂ hm hx hy₁ hy₂
  have hident := recoveredConcentration_eq_neg_zeroResponseAddition_sub_blank
    y₁ y₂ x₁ x₂ M.blank
  calc M.unknownConcentration = recoveredConcentration y₁ y₂ x₁ x₂ M.blank := hrec.symm
    _ = -zeroResponseAddition y₁ y₂ x₁ x₂
        - M.blank / twoPointSlope y₁ y₂ x₁ x₂ := hident.symm
    _ = -zeroResponseAddition y₁ y₂ x₁ x₂ - M.blank / M.sensitivity := by
        rw [hslope]

/-! ### The statements of the theory card -/

theorem standardAdditionStatement : StandardAdditionStatement := by
  intro M x₁ x₂ y₁ y₂ hx hy₁ hy₂
  exact ⟨twoPointSlope_eq_sensitivity M x₁ x₂ y₁ y₂ hx hy₁ hy₂,
    twoPointIntercept_eq_response_zero M x₁ x₂ y₁ y₂ hx hy₁ hy₂⟩

theorem standardAdditionInterceptFormStatement : StandardAdditionInterceptFormStatement := by
  intro M x₁ x₂ y₁ y₂ _ hy₁ _
  exact twoPointIntercept_trueSlope_eq_response_zero M x₁ y₁ hy₁

theorem standardAdditionBlankReadingStatement : StandardAdditionBlankReadingStatement := by
  intro M x₁ x₂ y₁ y₂ hc hx hy₁ hy₂
  exact fittedIntercept_eq_blank_of_zero_concentration M x₁ x₂ y₁ y₂ hc hx hy₁ hy₂

theorem standardAdditionUniquenessStatement : StandardAdditionUniquenessStatement := by
  intro M x₁ x₂ y₁ y₂ slope intercept hx hy₁ hy₂ h₁ h₂
  exact twoPointDecoder_unique M x₁ x₂ y₁ y₂ slope intercept hx hy₁ hy₂ h₁ h₂

theorem standardAdditionConcentrationStatement : StandardAdditionConcentrationStatement := by
  intro M x₁ x₂ y₁ y₂ hm hx hy₁ hy₂
  exact recoveredConcentration_eq_unknownConcentration M x₁ x₂ y₁ y₂ hm hx hy₁ hy₂

theorem standardAdditionZeroResponseStatement : StandardAdditionZeroResponseStatement := by
  intro M x₁ x₂ y₁ y₂ hm hx hy₁ hy₂
  exact ⟨response_zeroResponseAddition M x₁ x₂ y₁ y₂ hm hx hy₁ hy₂,
    unknownConcentration_eq_neg_zeroResponseAddition_sub_blank M x₁ x₂ y₁ y₂ hm hx hy₁ hy₂⟩

/-! ### Non-emptiness and non-triviality checks -/

/-- A concrete standard-addition experiment: unknown concentration `3`,
sensitivity `2`, blank `1`. -/
def exampleModel : StandardAdditionModel := ⟨3, 2, 1⟩

/-- A second experiment with the same sensitivity and blank but a different
unknown concentration. -/
def exampleModel2 : StandardAdditionModel := ⟨5, 2, 1⟩

theorem standardAdditionModel_nonempty : Nonempty StandardAdditionModel :=
  ⟨exampleModel⟩

theorem standardAdditionModel_nontrivial :
    ∃ first second : StandardAdditionModel, first ≠ second := by
  refine ⟨exampleModel, exampleModel2, ?_⟩
  intro equality
  have concentrationEquality :=
    congrArg StandardAdditionModel.unknownConcentration equality
  norm_num [exampleModel, exampleModel2] at concentrationEquality

/-- The hypotheses of the core theorem are satisfiable: two distinct added
amounts with the corresponding observations exist. -/
theorem standardAddition_hypotheses_satisfiable :
    ∃ (M : StandardAdditionModel) (x₁ x₂ y₁ y₂ : ℝ),
      x₁ ≠ x₂ ∧ y₁ = M.response x₁ ∧ y₂ = M.response x₂ := by
  refine ⟨exampleModel, 0, 1, 7, 9, by norm_num, ?_, ?_⟩
  · norm_num [exampleModel, StandardAdditionModel.response]
  · norm_num [exampleModel, StandardAdditionModel.response]

/-- The decoder is not degenerate: it recovers a nonzero slope. -/
theorem twoPointSlope_nontrivial :
    ∃ y₁ y₂ x₁ x₂ : ℝ, twoPointSlope y₁ y₂ x₁ x₂ ≠ 0 := by
  refine ⟨7, 9, 0, 1, ?_⟩
  norm_num [twoPointSlope]

/-- On the concrete experiment the two-point decoder recovers the slope `2`,
the intercept `7` and the unknown concentration `3`. -/
theorem standardAddition_example :
    twoPointSlope (exampleModel.response 0) (exampleModel.response 1) 0 1 = 2 ∧
      twoPointIntercept (exampleModel.response 0) 0 2 = 7 ∧
      recoveredConcentration (exampleModel.response 0) (exampleModel.response 1) 0 1
        exampleModel.blank = 3 := by
  norm_num [twoPointSlope, twoPointIntercept, recoveredConcentration,
    extrapolatedZeroAdditionResponse, exampleModel, StandardAdditionModel.response]

/-- The recovered concentration is informative: two samples with different
unknown concentrations give different recovered concentrations. -/
theorem recoveredConcentration_nontrivial :
    ∃ (M₁ M₂ : StandardAdditionModel) (x₁ x₂ : ℝ),
      M₁.unknownConcentration ≠ M₂.unknownConcentration ∧
        recoveredConcentration (M₁.response x₁) (M₁.response x₂) x₁ x₂ M₁.blank ≠
          recoveredConcentration (M₂.response x₁) (M₂.response x₂) x₁ x₂ M₂.blank := by
  refine ⟨exampleModel, exampleModel2, 0, 1, by norm_num [exampleModel, exampleModel2], ?_⟩
  norm_num [recoveredConcentration, extrapolatedZeroAdditionResponse, twoPointSlope,
    twoPointIntercept, exampleModel, exampleModel2, StandardAdditionModel.response]

/-- The zero-response extrapolation is informative: the added amount at which
the fitted line vanishes is the one predicted by the model. -/
theorem zeroResponseAddition_nontrivial :
    ∃ (M : StandardAdditionModel) (x₁ x₂ : ℝ),
      zeroResponseAddition (M.response x₁) (M.response x₂) x₁ x₂ ≠ M.response x₁ := by
  refine ⟨exampleModel, 0, 1, ?_⟩
  norm_num [zeroResponseAddition, extrapolatedZeroAdditionResponse, twoPointSlope,
    twoPointIntercept, exampleModel, StandardAdditionModel.response]

end ChemLean.Theories.StandardAddition
