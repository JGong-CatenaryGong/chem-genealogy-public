/-
ChemGenealogy.Domains.Analytical.StandardAddition

The standard-addition bundle for XRD-ID-01.

Model. A sample contains an unknown analyte concentration `c`. Additions of a
standard at concentrations `x` produce the corrected signal

  S = m (c + x) + b,

where `m` is the sensitivity (signal per concentration unit) and `b` is the
blank signal under a declared blank convention. The response is affine in `x`:

  slope     = m
  intercept = m c + b.

The affine decoder is the shared `ChemGenealogy.decodeTwoPoints`; this module
does not prove a second affine decoder.

Blank convention. `BlankConvention.blankCorrected` declares that the reported
signal has already been blank-subtracted, so the blank signal is `0`.
`BlankConvention.declaredBlank b` declares a measured blank signal `b`. The
concentration decoder consumes the convention explicitly, so a totalized
division by a zero sensitivity cannot silently stand in for a physical blank
model.

Scope and non-claims. Two distinct additions determine the slope and intercept
of the corrected response. They determine `c` only together with a declared
blank and a nonzero sensitivity. Standard addition and external calibration
agree when they use the same sensitivity and the same blank model; the
formal iff is about that identification condition, not about matrix effects,
detection limits, or noise. The exact two-point decoder is noise-free and is
not a noise-robust estimator, especially when the two additions are close.
-/
import ChemGenealogy.Core.LinearObservation
import ChemGenealogy.Core.Certificate

namespace ChemGenealogy
namespace Analytical
namespace StandardAddition

/-! ## The corrected standard-addition model -/

/-- A standard-addition parameter point: sensitivity `m`, unknown sample
concentration `c`, and blank signal `b` under a declared blank convention. -/
structure StandardAdditionModel where
  m : ℝ
  c : ℝ
  b : ℝ

namespace StandardAdditionModel

/-- The corrected signal at added standard concentration `x`:
`S = m (c + x) + b`. -/
noncomputable def observe (p : StandardAdditionModel) (x : ℝ) : ℝ :=
  p.m * (p.c + x) + p.b

/-- The affine form `S = m x + (m c + b)` consumed by the core decoder. -/
theorem observe_eq_affine (p : StandardAdditionModel) (x : ℝ) :
    p.observe x = p.m * x + (p.m * p.c + p.b) := by
  unfold observe
  ring

end StandardAdditionModel

/-! ## Blank conventions and concentration decoding -/

/-- The declared blank convention. `blankCorrected` sets the blank signal to
zero; `declaredBlank b` fixes the measured blank signal to `b`. -/
inductive BlankConvention where
  | blankCorrected
  | declaredBlank (b : ℝ)

namespace BlankConvention

/-- The blank signal associated with a declared convention. -/
noncomputable def blankSignal : BlankConvention → ℝ
  | .blankCorrected => 0
  | .declaredBlank b => b

end BlankConvention

/-- Decode the concentration from a corrected affine intercept, a declared
blank convention, and a sensitivity. -/
noncomputable def decodeConcentration (conv : BlankConvention) (m intercept : ℝ) : ℝ :=
  (intercept - conv.blankSignal) / m

/-- Under a nonzero sensitivity and a blank convention that matches the model's
blank signal, decoding the model intercept returns the original concentration. -/
theorem decodeConcentration_correct {p : StandardAdditionModel}
    {conv : BlankConvention} (hm : p.m ≠ 0) (hb : p.b = conv.blankSignal) :
    decodeConcentration conv p.m (p.m * p.c + p.b) = p.c := by
  unfold decodeConcentration
  rw [hb]
  field_simp [hm]

/-- The shared core decoder, applied to two standard-addition observations at
distinct additions, returns the sensitivity and intercept `m c + b`. -/
theorem decodeTwoPoints_SA {p : StandardAdditionModel} {x₁ x₂ : ℝ}
    (hx : x₁ ≠ x₂) :
    decodeTwoPoints x₁ x₂ (p.observe x₁) (p.observe x₂) =
      (p.m, p.m * p.c + p.b) := by
  simpa [StandardAdditionModel.observe_eq_affine] using
    (decodeTwoPoints_correct (slope := p.m)
      (intercept := p.m * p.c + p.b) hx)

/-- Two-addition decoding followed by concentration decoding returns the
original concentration under the declared blank convention and nonzero
sensitivity. -/
theorem decodeSA_concentration_correct {p : StandardAdditionModel}
    {conv : BlankConvention} {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) (hm : p.m ≠ 0)
    (hb : p.b = conv.blankSignal) :
    let obs := decodeTwoPoints x₁ x₂ (p.observe x₁) (p.observe x₂)
    decodeConcentration conv p.m obs.2 = p.c := by
  dsimp only
  rw [decodeTwoPoints_SA hx]
  exact decodeConcentration_correct hm hb

/-! ## External calibration and the sensitivity/blank condition -/

/-- An external calibration affine response `S = mExt c + bExt`. -/
structure ExternalCalibration where
  m : ℝ
  b : ℝ

namespace ExternalCalibration

/-- The calibration signal at concentration `c`. -/
noncomputable def signal (e : ExternalCalibration) (c : ℝ) : ℝ :=
  e.m * c + e.b

/-- The calibration estimate of the concentration from a signal. -/
noncomputable def estimate (e : ExternalCalibration) (S : ℝ) : ℝ :=
  (S - e.b) / e.m

/-- A nonzero-sensitivity external calibration estimates the concentration of
its own model-generated signal correctly. -/
theorem estimate_signal (e : ExternalCalibration) {c : ℝ} (hm : e.m ≠ 0) :
    e.estimate (e.signal c) = c := by
  unfold estimate signal
  field_simp [hm]

end ExternalCalibration

/-- The corrected standard-addition response and the external calibration
response agree at every addition if and only if they have the same sensitivity
and the same blank. This is the model-level sensitivity/blank identification
condition. -/
theorem standardAddition_external_response_agree_iff
    {m c b mExt bExt : ℝ} :
    (∀ x : ℝ, m * (c + x) + b = mExt * (c + x) + bExt) ↔
      m = mExt ∧ b = bExt := by
  constructor
  · intro h
    have h0 : m * c + b = mExt * c + bExt := by simpa using h 0
    have h1 : m * (c + 1) + b = mExt * (c + 1) + bExt := by simpa using h 1
    have hm : m = mExt := by
      nlinarith
    have hb : b = bExt := by
      subst hm
      linarith
    exact ⟨hm, hb⟩
  · rintro ⟨rfl, rfl⟩
    intro x
    rfl

/-- Operational form of the identification condition: two signal-to-
concentration estimators agree for every signal if and only if they use the
same sensitivity and the same blank. Nonzero sensitivities are explicit
premises because division by zero is not a physical calibration. -/
theorem standardAddition_external_estimate_agree_iff
    {m b mExt bExt : ℝ} (hm : m ≠ 0) (hmExt : mExt ≠ 0) :
    (∀ S : ℝ, (S - b) / m = (S - bExt) / mExt) ↔
      m = mExt ∧ b = bExt := by
  constructor
  · intro h
    have h0 : (0 : ℝ) = (b - bExt) / mExt := by
      have := h b
      simpa using this
    have hb : b = bExt := by
      have hz : b - bExt = 0 := by
        have h' := congrArg (fun z => z * mExt) h0
        field_simp [hmExt] at h'
        linarith
      linarith
    have h1 : (1 : ℝ) / m = 1 / mExt := by
      have := h (b + 1)
      have hb1 : (b + 1 - b) / m = 1 / m := by ring
      have hb2 : (b + 1 - bExt) / mExt = 1 / mExt := by rw [hb]; ring
      rw [hb1, hb2] at this
      exact this
    have hm_eq : m = mExt := by
      rw [div_eq_div_iff hm hmExt] at h1
      linarith
    exact ⟨hm_eq, hb⟩
  · rintro ⟨rfl, rfl⟩
    intro S
    rfl

/-! ## Packaged standard-addition decoder certificate -/

/-- Premises for the packaged standard-addition decoder: the declared
sensitivity and blank are supplied by the calibration/blank protocol, and the
sensitivity is nonzero so that the concentration decoder has a defined
physical denominator. -/
def saDecoderPremises (m b : ℝ) : List (Premise StandardAdditionModel) :=
  [ ⟨"sa.premise.sensitivity", fun p => p.m = m⟩,
    ⟨"sa.premise.blank", fun p => p.b = b⟩,
    ⟨"sa.premise.sensitivity.nonzero", fun p => p.m ≠ 0⟩ ]

theorem saDecoderPremises_sensitivity_mem (m b : ℝ) :
    (⟨"sa.premise.sensitivity", fun p : StandardAdditionModel => p.m = m⟩ :
      Premise StandardAdditionModel) ∈ saDecoderPremises m b := by
  simp [saDecoderPremises]

theorem saDecoderPremises_blank_mem (m b : ℝ) :
    (⟨"sa.premise.blank", fun p : StandardAdditionModel => p.b = b⟩ :
      Premise StandardAdditionModel) ∈ saDecoderPremises m b := by
  simp [saDecoderPremises]

theorem saDecoderPremises_sensitivity_nonzero_mem (m b : ℝ) :
    (⟨"sa.premise.sensitivity.nonzero",
        fun p : StandardAdditionModel => p.m ≠ 0⟩ :
      Premise StandardAdditionModel) ∈ saDecoderPremises m b := by
  simp [saDecoderPremises]

/-- The packaged decoder observes two additions at `x = 0` and `x = 1`, decodes
the affine parameters with the shared core decoder, and applies the declared
blank convention. -/
noncomputable def saDecoderSystem (m b : ℝ) :
    DecoderSystem StandardAdditionModel where
  Obs := ℝ × ℝ
  Candidate := ℝ
  observe p := (p.observe 0, p.observe 1)
  candidateOf p := p.c
  decode obs :=
    let s := decodeTwoPoints 0 1 obs.1 obs.2
    decodeConcentration (BlankConvention.declaredBlank b) m s.2

/-- Decoder correctness for every parameter point with the declared sensitivity
and blank. The nonzero sensitivity is derived from the named premises rather
than supplied as a separate argument. -/
theorem saDecoderSystem_correct (m b : ℝ)
    (p : StandardAdditionModel)
    (hp : PremisesHold (saDecoderPremises m b) p) :
    (saDecoderSystem m b).decode ((saDecoderSystem m b).observe p) =
      (saDecoderSystem m b).candidateOf p := by
  have hm_eq : p.m = m := hp _ (saDecoderPremises_sensitivity_mem m b)
  have hb_eq : p.b = b := hp _ (saDecoderPremises_blank_mem m b)
  have hp_m : p.m ≠ 0 := hp _ (saDecoderPremises_sensitivity_nonzero_mem m b)
  have hp_b : p.b = (BlankConvention.declaredBlank b).blankSignal := by
    simpa [BlankConvention.blankSignal] using hb_eq
  have h := decodeSA_concentration_correct (p := p)
    (conv := BlankConvention.declaredBlank b) (x₁ := 0) (x₂ := 1)
    (by norm_num) hp_m hp_b
  dsimp only [saDecoderSystem]
  simpa [hm_eq] using h

/-- A packaged `DecoderCertificate` for a declared sensitivity and blank. The
nonzero-sensitivity premise is part of the certificate's premise list, so the
certificate is self-contained. -/
noncomputable def saDecoderCertificate (m b : ℝ) :
    DecoderCertificate StandardAdditionModel where
  left :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.standard-addition.input"
      artifactVersion := "xrd-v1"
      context := "standard-addition"
      provenance := "docs/XRD.md" }
  right :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.standard-addition.output"
      artifactVersion := "xrd-v1"
      context := "standard-addition"
      provenance := "docs/XRD.md" }
  system := saDecoderSystem m b
  premises := saDecoderPremises m b
  correct := saDecoderSystem_correct m b

/-- Agreement with external calibration: when the calibration and the standard
addition share the sensitivity and blank, applying the external calibration to
the sample signal gives the same concentration as the standard-addition
decoder. The nonzero sensitivity is derived from the decoder premises. -/
theorem saDecoder_agrees_with_external (m b : ℝ)
    (e : ExternalCalibration) (hm_eq : e.m = m) (hb_eq : e.b = b)
    (p : StandardAdditionModel)
    (hp : PremisesHold (saDecoderPremises m b) p) :
    (saDecoderSystem m b).decode ((saDecoderSystem m b).observe p) =
      e.estimate (p.observe 0) := by
  have hdec := saDecoderSystem_correct m b p hp
  rw [hdec]
  have hp_m : p.m = m := hp _ (saDecoderPremises_sensitivity_mem m b)
  have hp_b : p.b = b := hp _ (saDecoderPremises_blank_mem m b)
  have hp_m_ne : p.m ≠ 0 :=
    hp _ (saDecoderPremises_sensitivity_nonzero_mem m b)
  have hm : m ≠ 0 := by rw [← hp_m]; exact hp_m_ne
  have hsig : p.observe 0 = e.signal p.c := by
    unfold StandardAdditionModel.observe ExternalCalibration.signal
    rw [hp_m, hp_b, hm_eq, hb_eq]
    ring
  rw [hsig]
  have hem : e.m ≠ 0 := by rw [hm_eq]; exact hm
  exact (ExternalCalibration.estimate_signal e hem).symm

/-! ## Non-vacuity witness -/

/-- A concrete standard-addition point: `m = 2`, `c = 3`, `b = 1`. -/
def saExample : StandardAdditionModel :=
  { m := 2, c := 3, b := 1 }

/-- The first addition gives signal `7`. -/
theorem saExample_observe_zero : saExample.observe 0 = 7 := by
  norm_num [saExample, StandardAdditionModel.observe]

/-- The second addition gives signal `9`. -/
theorem saExample_observe_one : saExample.observe 1 = 9 := by
  norm_num [saExample, StandardAdditionModel.observe]

/-- Two-addition decoding recovers `c = 3` under the declared blank `b = 1`. -/
theorem saExample_decode :
    let obs := decodeTwoPoints 0 1 (saExample.observe 0) (saExample.observe 1)
    decodeConcentration (BlankConvention.declaredBlank 1) 2 obs.2 = 3 := by
  dsimp only
  rw [saExample_observe_zero, saExample_observe_one]
  norm_num [decodeTwoPoints, twoPointSlope, twoPointIntercept,
    decodeConcentration, BlankConvention.blankSignal]

/-- Concrete decoder non-vacuity for the packaged decoder. -/
theorem saDecoder_example :
    (saDecoderSystem 2 1).decode ((saDecoderSystem 2 1).observe saExample) =
      (3 : ℝ) := by
  have h := saExample_decode
  simpa [saDecoderSystem, saExample] using h

/-! ## Definitional kind, form, and premise pins -/

/-- Kind pin: the standard-addition decoder is distinguishability evidence. -/
example :
    certificateKind
        (.distinguishability (.decoder (saDecoderCertificate 2 1))) =
      .distinguishability :=
  rfl

/-- Form pin: the standard-addition decoder keeps its decoder form. -/
example :
    DistinguishabilityCertificate.formTag
        (.decoder (saDecoderCertificate 2 1)) =
      "decoder" :=
  rfl

/-- Premise-ID pin used by the registry fragment. -/
example : premiseIDs (saDecoderPremises 2 1) =
    ["sa.premise.sensitivity", "sa.premise.blank",
     "sa.premise.sensitivity.nonzero"] :=
  rfl

end StandardAddition
end Analytical
end ChemGenealogy
