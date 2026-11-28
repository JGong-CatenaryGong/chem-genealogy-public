/-
ChemGenealogy.Domains.Analytical.WilliamsonHall

The isotropic Williamson–Hall bundle for XRD-ID-01.

Model. After instrumental broadening has been corrected, a single reflection at
Bragg angle `θ` is summarized by the peak width `β` (a declared peak-width
convention, for example FWHM) and the abscissa `x = sin θ`. The isotropic
Williamson–Hall observation is

  y = β cos θ = K λX / D + 4 ε x,

where `D` is the crystallite size, `ε` is the microstrain, `K` is the shape
factor, and `λX` is the wavelength. The observation is affine in `x`:

  slope     = 4 ε
  intercept = K λX / D.

The affine decoder is the shared `ChemGenealogy.decodeTwoPoints`; this module
does not prove a second affine decoder. Positivity of the size is a separate
domain premise, never a hidden consequence of totalized real division.

Scope and non-models. The formal model is isotropic, uses one declared
peak-width convention, assumes that instrumental broadening has been removed,
and treats `K` and `λX` as fixed conventions. It does not model anisotropic
size or strain broadening, stacking faults or other unmodelled defects, a
distribution of crystallite sizes or strains, inconsistent FWHM/integral-breadth
conventions, or uncorrected instrumental broadening. The exact two-point
decoder is noise-free; it is not a noise-robust estimator, especially when the
two abscissas are close.
-/
import ChemGenealogy.Core.LinearObservation
import ChemGenealogy.Core.Certificate

namespace ChemGenealogy
namespace Analytical
namespace WilliamsonHall

/-! ## The isotropic Williamson–Hall parameter point -/

/-- A parameter point of the isotropic Williamson–Hall model: crystallite size
`D`, microstrain `ε`, shape factor `K`, and wavelength `lambdaX`. -/
structure WHParams where
  D : ℝ
  ε : ℝ
  K : ℝ
  lambdaX : ℝ

namespace WHParams

/-- The affine slope `4 ε` of the corrected Williamson–Hall plot. -/
noncomputable def slope (p : WHParams) : ℝ :=
  4 * p.ε

/-- The affine intercept `K λX / D` of the corrected Williamson–Hall plot. -/
noncomputable def intercept (p : WHParams) : ℝ :=
  p.K * p.lambdaX / p.D

/-- The corrected isotropic Williamson–Hall observation at `x = sin θ`. It is
written in affine form so the shared core decoder applies definitionally. -/
noncomputable def observe (p : WHParams) (x : ℝ) : ℝ :=
  p.slope * x + p.intercept

/-- The affine form of the observation used by the core decoder. -/
@[simp] theorem observe_eq (p : WHParams) (x : ℝ) :
    p.observe x = p.slope * x + p.intercept := rfl

/-- The chemically stated Williamson–Hall observation
`y = K λX / D + 4 ε x`. -/
theorem observe_eq_form (p : WHParams) (x : ℝ) :
    p.observe x = p.K * p.lambdaX / p.D + 4 * p.ε * x := by
  unfold observe slope intercept
  ring

/-- The slope is exactly the strain term `4 ε`. -/
theorem slope_eq (p : WHParams) : p.slope = 4 * p.ε := rfl

/-- The intercept is exactly `K λX / D`. -/
theorem intercept_eq (p : WHParams) : p.intercept = p.K * p.lambdaX / p.D := rfl

end WHParams

/-! ## The angle-level form of the model -/

/-- The diffraction abscissa `x = sin θ`. -/
noncomputable def sinTheta (θ : ℝ) : ℝ :=
  Real.sin θ

/-- The corrected Williamson–Hall ordinate `y = β cos θ`. -/
noncomputable def betaCosTheta (β θ : ℝ) : ℝ :=
  β * Real.cos θ

/-- The isotropic Williamson–Hall relation between a peak width `β`, an angle
`θ`, and a parameter point: `β cos θ = K λX / D + 4 ε sin θ`. This is the
angle-level statement whose right-hand side is the affine observation at
`x = sin θ`. -/
def SatisfiesWHRelation (p : WHParams) (β θ : ℝ) : Prop :=
  betaCosTheta β θ = p.K * p.lambdaX / p.D + 4 * p.ε * sinTheta θ

/-- The affine observation at `x = sin θ` is exactly the right-hand side of the
angle-level Williamson–Hall relation. -/
theorem observe_sinTheta (p : WHParams) (θ : ℝ) :
    p.observe (sinTheta θ) =
      p.K * p.lambdaX / p.D + 4 * p.ε * sinTheta θ :=
  p.observe_eq_form (sinTheta θ)

/-- A peak width and angle satisfy the angle-level relation exactly when the
ordinate `β cos θ` equals the affine observation at `x = sin θ`. -/
theorem satisfiesWHRelation_iff (p : WHParams) (β θ : ℝ) :
    SatisfiesWHRelation p β θ ↔ betaCosTheta β θ = p.observe (sinTheta θ) := by
  unfold SatisfiesWHRelation
  rw [observe_sinTheta]

/-! ## Two-reflection decoding -/

/-- Domain-level decoder for size and strain from a decoded affine slope and
intercept: `D = K λX / intercept` and `ε = slope / 4`. The positivity
conditions are explicit hypotheses of the correctness theorem, not properties
of totalized division. -/
noncomputable def decodeSizeStrain (K lambdaX slope intercept : ℝ) : ℝ × ℝ :=
  (K * lambdaX / intercept, slope / 4)

/-- The domain decoder returns the original positive size and strain whenever
the affine parameters came from a physical parameter point with positive
`K λX`, positive decoded intercept, and positive size. -/
theorem decodeSizeStrain_correct {K lambdaX D ε slope intercept : ℝ}
    (hKlam : 0 < K * lambdaX) (hint : 0 < intercept)
    (hslope : slope = 4 * ε) (hintercept : intercept = K * lambdaX / D)
    (hD : 0 < D) :
    decodeSizeStrain K lambdaX slope intercept = (D, ε) := by
  have hKlam_ne : K * lambdaX ≠ 0 := ne_of_gt hKlam
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hint_ne : intercept ≠ 0 := ne_of_gt hint
  unfold decodeSizeStrain
  apply Prod.ext
  · rw [hintercept]
    field_simp [hKlam_ne, hD_ne, hint_ne]
  · rw [hslope]
    ring

/-- Under positive `K λX` and positive intercept, the decoded size is positive.
This is the separate positivity consequence, not a decoder hidden premise. -/
theorem decodeSizeStrain_size_pos {K lambdaX slope intercept : ℝ}
    (hKlam : 0 < K * lambdaX) (hint : 0 < intercept) :
    0 < (decodeSizeStrain K lambdaX slope intercept).1 := by
  unfold decodeSizeStrain
  exact div_pos hKlam hint

/-- The shared core decoder, applied to two model-generated observations at
distinct abscissas, returns the affine slope `4 ε` and intercept `K λX / D`.
This is a direct reuse of `ChemGenealogy.decodeTwoPoints_correct`; no
independent affine proof is introduced. -/
theorem decodeTwoPoints_WH {p : WHParams} {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) :
    decodeTwoPoints x₁ x₂ (p.observe x₁) (p.observe x₂) = (p.slope, p.intercept) := by
  simpa [WHParams.observe] using
    (decodeTwoPoints_correct (slope := p.slope) (intercept := p.intercept) hx)

/-- Two reflections with distinct `sin θ` decode the original positive size and
strain. The proof first uses the core affine decoder and then the domain-level
size/strain formulas. -/
theorem decodeWH_sizeStrain_correct {p : WHParams} {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂)
    (hK : 0 < p.K) (hWave : 0 < p.lambdaX) (hD : 0 < p.D) :
    let obs := decodeTwoPoints x₁ x₂ (p.observe x₁) (p.observe x₂)
    decodeSizeStrain p.K p.lambdaX obs.1 obs.2 = (p.D, p.ε) := by
  dsimp only
  rw [decodeTwoPoints_WH hx]
  exact decodeSizeStrain_correct (mul_pos hK hWave)
    (div_pos (mul_pos hK hWave) hD) rfl rfl hD

/-- The same correctness statement for unit shape factor and unit wavelength.
This is the form consumed by the packaged decoder certificate, which fixes
`K = λX = 1` as the declared convention. -/
theorem decodeWH_sizeStrain_unit_correct {p : WHParams} {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂)
    (hK : p.K = 1) (hWave : p.lambdaX = 1) (hD : 0 < p.D) :
    let obs := decodeTwoPoints x₁ x₂ (p.observe x₁) (p.observe x₂)
    decodeSizeStrain 1 1 obs.1 obs.2 = (p.D, p.ε) := by
  have hKpos : 0 < p.K := by rw [hK]; norm_num
  have hWpos : 0 < p.lambdaX := by rw [hWave]; norm_num
  have h := decodeWH_sizeStrain_correct (p := p) (x₁ := x₁) (x₂ := x₂)
    hx hKpos hWpos hD
  simpa [hK, hWave] using h

/-- The decoded size is positive for model-generated observations at distinct
abscissas and positive `K`, `λX`, `D`. -/
theorem decodeWH_size_pos {p : WHParams} {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂)
    (hK : 0 < p.K) (hWave : 0 < p.lambdaX) (hD : 0 < p.D) :
    let obs := decodeTwoPoints x₁ x₂ (p.observe x₁) (p.observe x₂)
    0 < (decodeSizeStrain p.K p.lambdaX obs.1 obs.2).1 := by
  dsimp only
  rw [decodeTwoPoints_WH hx]
  exact decodeSizeStrain_size_pos (mul_pos hK hWave)
    (div_pos (mul_pos hK hWave) hD)

/-! ## The single-reflection counterexample -/

/-- The first unit-convention witness: `D = 1`, `ε = 0`, `K = λX = 1`. -/
def exampleA : WHParams :=
  { D := 1, ε := 0, K := 1, lambdaX := 1 }

/-- The second unit-convention witness: `D = 2`, `ε = 1/8`, `K = λX = 1`. -/
noncomputable def exampleB : WHParams :=
  { D := 2, ε := 1 / 8, K := 1, lambdaX := 1 }

/-- At `K = λX = x = 1`, the first witness gives `y = 1`. -/
theorem exampleA_observe_one : exampleA.observe 1 = 1 := by
  norm_num [exampleA, WHParams.observe, WHParams.slope, WHParams.intercept]

/-- At `K = λX = x = 1`, the second witness gives `y = 1` as well. -/
theorem exampleB_observe_one : exampleB.observe 1 = 1 := by
  norm_num [exampleB, WHParams.observe, WHParams.slope, WHParams.intercept]

/-- The two witnesses differ as parameter points. -/
theorem exampleA_ne_exampleB : exampleA ≠ exampleB := by
  intro h
  have hD : exampleA.D = exampleB.D := congrArg WHParams.D h
  norm_num [exampleA, exampleB] at hD

/-- Both witness sizes are positive. -/
theorem exampleA_positive_size : 0 < exampleA.D := by norm_num [exampleA]

theorem exampleB_positive_size : 0 < exampleB.D := by norm_num [exampleB]

/-- At the second abscissa `x = 0`, the first witness has `y = 1`. -/
theorem exampleA_observe_zero : exampleA.observe 0 = 1 := by
  norm_num [exampleA, WHParams.observe, WHParams.slope, WHParams.intercept]

/-- At the second abscissa `x = 0`, the second witness has `y = 1/2`. -/
theorem exampleB_observe_zero : exampleB.observe 0 = 1 / 2 := by
  norm_num [exampleB, WHParams.observe, WHParams.slope, WHParams.intercept]

/-- The first witness has zero slope. -/
theorem exampleA_slope : exampleA.slope = 0 := by
  norm_num [exampleA, WHParams.slope]

/-- The second witness has slope `1/2`. -/
theorem exampleB_slope : exampleB.slope = 1 / 2 := by
  norm_num [exampleB, WHParams.slope]

/-- The first witness has intercept `1`. -/
theorem exampleA_intercept : exampleA.intercept = 1 := by
  norm_num [exampleA, WHParams.intercept]

/-- The second witness has intercept `1/2`. -/
theorem exampleB_intercept : exampleB.intercept = 1 / 2 := by
  norm_num [exampleB, WHParams.intercept]

/-- Non-vacuity witness: two physically admissible points with positive size,
distinct parameters, and the same single-reflection observation at `x = 1`. -/
theorem singleReflection_witness_nonvacuous :
    ∃ p q : WHParams,
      0 < p.D ∧ 0 < q.D ∧ p ≠ q ∧ p.observe 1 = q.observe 1 := by
  refine ⟨exampleA, exampleB, exampleA_positive_size, exampleB_positive_size,
    exampleA_ne_exampleB, ?_⟩
  rw [exampleA_observe_one, exampleB_observe_one]

/-- Non-degeneracy witness: the two ambiguous points have different affine
slopes and intercepts, one has nonzero strain, and they are separated at the
second abscissa. The single-reflection ambiguity is therefore not a relabelling
of one and the same affine model. -/
theorem singleReflection_witness_nondegenerate :
    exampleA.slope ≠ exampleB.slope ∧
    exampleA.intercept ≠ exampleB.intercept ∧
    exampleB.ε ≠ 0 ∧
    exampleA.observe 0 ≠ exampleB.observe 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exampleA_slope, exampleB_slope]; norm_num
  · rw [exampleA_intercept, exampleB_intercept]; norm_num
  · norm_num [exampleB]
  · rw [exampleA_observe_zero, exampleB_observe_zero]; norm_num

/-! ## A one-parameter family of ambiguous points -/

/-- The family `D = t`, `ε = (1 - 1/t)/4`, `K = λX = 1`. For every positive
`t`, the unit-convention observation at `x = 1` is exactly `1`. -/
noncomputable def ambiguityFamily (t : ℝ) : WHParams where
  D := t
  ε := (1 - 1 / t) / 4
  K := 1
  lambdaX := 1

/-- Every positive member of the family reproduces `y = 1` at `x = 1`. -/
theorem ambiguityFamily_observe_one {t : ℝ} (ht : 0 < t) :
    (ambiguityFamily t).observe 1 = 1 := by
  unfold ambiguityFamily WHParams.observe WHParams.slope WHParams.intercept
  field_simp [ne_of_gt ht]
  ring

/-- The family is injective: distinct size parameters give distinct parameter
points. Together with `ambiguityFamily_observe_one` this gives infinitely many
parameter points with the same single-reflection observation. -/
theorem ambiguityFamily_injective : Function.Injective ambiguityFamily := by
  intro t s h
  have hD : (ambiguityFamily t).D = (ambiguityFamily s).D :=
    congrArg WHParams.D h
  simpa [ambiguityFamily] using hD

/-- Members of the family with positive parameter have positive size. -/
theorem ambiguityFamily_positive_size {t : ℝ} (ht : 0 < t) :
    0 < (ambiguityFamily t).D := by
  simpa [ambiguityFamily] using ht

/-- The family packages non-uniqueness with positive size: two distinct
positive parameters `t ≠ s` give distinct points, both positive-size, with the
same observation at `x = 1`. -/
theorem ambiguityFamily_distinct {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hne : t ≠ s) :
    ambiguityFamily t ≠ ambiguityFamily s ∧
      (ambiguityFamily t).observe 1 = (ambiguityFamily s).observe 1 ∧
      0 < (ambiguityFamily t).D ∧ 0 < (ambiguityFamily s).D := by
  refine ⟨?_, ?_, ambiguityFamily_positive_size ht,
    ambiguityFamily_positive_size hs⟩
  · intro h
    exact hne (ambiguityFamily_injective h)
  · rw [ambiguityFamily_observe_one ht, ambiguityFamily_observe_one hs]

/-! ## Object-level refutation -/

/-- The object-level uniqueness claim: for unit shape factor and wavelength, a
single observation at `x = 1` determines the positive size/strain pair. -/
def SingleReflectionDeterminesSizeStrain : Prop :=
  ∀ p q : WHParams,
    0 < p.D → 0 < q.D →
    p.K = 1 → q.K = 1 →
    p.lambdaX = 1 → q.lambdaX = 1 →
    p.observe 1 = q.observe 1 → p.D = q.D ∧ p.ε = q.ε

/-- The object-level uniqueness claim is false. The counterexample is the
explicit pair `(D = 1, ε = 0)` and `(D = 2, ε = 1/8)` at `K = λX = x = 1`. -/
theorem singleReflectionDetermines_false :
    ¬ SingleReflectionDeterminesSizeStrain := by
  intro h
  have hsame : exampleA.observe 1 = exampleB.observe 1 := by
    rw [exampleA_observe_one, exampleB_observe_one]
  have hpair := h exampleA exampleB exampleA_positive_size exampleB_positive_size
    (by norm_num [exampleA]) (by norm_num [exampleB])
    (by norm_num [exampleA]) (by norm_num [exampleB]) hsame
  have hD : exampleA.D = exampleB.D := hpair.1
  norm_num [exampleA, exampleB] at hD

/-! ## Typed refutation certificate -/

/-- Premises for the single-reflection refutation: both parameter points have
positive crystallite size, and both use the declared unit shape factor and unit
wavelength. -/
def singleReflectionPremises : List (Premise (WHParams × WHParams)) :=
  [ ⟨"xrd.premise.size.left", fun pq => 0 < pq.1.D⟩,
    ⟨"xrd.premise.size.right", fun pq => 0 < pq.2.D⟩,
    ⟨"xrd.premise.shapeFactor.left", fun pq => pq.1.K = 1⟩,
    ⟨"xrd.premise.shapeFactor.right", fun pq => pq.2.K = 1⟩,
    ⟨"xrd.premise.wavelength.left", fun pq => pq.1.lambdaX = 1⟩,
    ⟨"xrd.premise.wavelength.right", fun pq => pq.2.lambdaX = 1⟩ ]

/-- The explicit counterexample satisfies every declared premise. -/
theorem singleReflectionPremises_hold :
    PremisesHold singleReflectionPremises (exampleA, exampleB) := by
  intro p hp
  simp only [singleReflectionPremises, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [exampleA, exampleB]

/-- The typed refutation certificate. The counterexample is data, not a bare
status flag: it carries the two parameter points, the premise proof, the
matched observation at `x = 1`, and the proof that their size/strain pairs
differ. -/
noncomputable def singleReflectionRefutation :
    RefutationCertificate (WHParams × WHParams) where
  left :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.one-reflection.antecedent"
      artifactVersion := "xrd-v1"
      context := "isotropic-WH"
      provenance := "docs/XRD.md" }
  right :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.one-reflection.consequent"
      artifactVersion := "xrd-v1"
      context := "isotropic-WH"
      provenance := "docs/XRD.md" }
  premises := singleReflectionPremises
  antecedent := fun pq => pq.1.observe 1 = pq.2.observe 1
  consequent := fun pq => pq.1.D = pq.2.D ∧ pq.1.ε = pq.2.ε
  witness := (exampleA, exampleB)
  premise_holds := singleReflectionPremises_hold
  antecedent_holds := by
    change exampleA.observe 1 = exampleB.observe 1
    rw [exampleA_observe_one, exampleB_observe_one]
  consequent_fails := by
    intro h
    have hD : exampleA.D = exampleB.D := h.1
    norm_num [exampleA, exampleB] at hD

/-- The certificate really refutes its declared consequent at its witness. -/
theorem singleReflectionRefutation_refutes :
    singleReflectionRefutation.antecedent singleReflectionRefutation.witness ∧
      ¬ singleReflectionRefutation.consequent
          singleReflectionRefutation.witness :=
  singleReflectionRefutation.refutes

/-! ## Packaged two-reflection decoder certificate -/

/-- Premises for the packaged decoder: positive size and the declared unit
shape factor and unit wavelength. -/
def whDecoderPremises : List (Premise WHParams) :=
  [ ⟨"xrd.premise.decoder.size.positive", fun p => 0 < p.D⟩,
    ⟨"xrd.premise.decoder.shapeFactor.unit", fun p => p.K = 1⟩,
    ⟨"xrd.premise.decoder.wavelength.unit", fun p => p.lambdaX = 1⟩ ]

theorem whDecoderPremises_size_mem :
    (⟨"xrd.premise.decoder.size.positive", fun p : WHParams => 0 < p.D⟩ :
      Premise WHParams) ∈ whDecoderPremises := by
  simp [whDecoderPremises]

theorem whDecoderPremises_shape_mem :
    (⟨"xrd.premise.decoder.shapeFactor.unit", fun p : WHParams => p.K = 1⟩ :
      Premise WHParams) ∈ whDecoderPremises := by
  simp [whDecoderPremises]

theorem whDecoderPremises_wave_mem :
    (⟨"xrd.premise.decoder.wavelength.unit", fun p : WHParams => p.lambdaX = 1⟩ :
      Premise WHParams) ∈ whDecoderPremises := by
  simp [whDecoderPremises]

/-- The packaged decoder observes the two reflections at `x = 0` and `x = 1`,
decodes the affine parameters with the shared core decoder, and returns the
size/strain pair. `K = λX = 1` is the declared unit convention of this
certificate. -/
noncomputable def whDecoderSystem : DecoderSystem WHParams where
  Obs := ℝ × ℝ
  Candidate := ℝ × ℝ
  observe p := (p.observe 0, p.observe 1)
  candidateOf p := (p.D, p.ε)
  decode obs :=
    let s := decodeTwoPoints 0 1 obs.1 obs.2
    decodeSizeStrain 1 1 s.1 s.2

/-- Decoder correctness for every parameter point satisfying the named
premises. -/
theorem whDecoderSystem_correct (p : WHParams)
    (hp : PremisesHold whDecoderPremises p) :
    whDecoderSystem.decode (whDecoderSystem.observe p) =
      whDecoderSystem.candidateOf p := by
  have hD : 0 < p.D := hp _ whDecoderPremises_size_mem
  have hK : p.K = 1 := hp _ whDecoderPremises_shape_mem
  have hWave : p.lambdaX = 1 := hp _ whDecoderPremises_wave_mem
  dsimp only [whDecoderSystem]
  exact decodeWH_sizeStrain_unit_correct (x₁ := 0) (x₂ := 1)
    (by norm_num) hK hWave hD

/-- The packaged `DecoderCertificate`. -/
noncomputable def whDecoderCertificate : DecoderCertificate WHParams where
  left :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.two-reflection.input"
      artifactVersion := "xrd-v1"
      context := "isotropic-WH"
      provenance := "docs/XRD.md" }
  right :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.two-reflection.output"
      artifactVersion := "xrd-v1"
      context := "isotropic-WH"
      provenance := "docs/XRD.md" }
  system := whDecoderSystem
  premises := whDecoderPremises
  correct := whDecoderSystem_correct

/-- Concrete decoder non-vacuity: the packed decoder returns `(1, 0)` from the
two observations of the first ambiguity witness. -/
theorem whDecoder_exampleA :
    let obs := decodeTwoPoints 0 1 (exampleA.observe 0) (exampleA.observe 1)
    decodeSizeStrain 1 1 obs.1 obs.2 = (1, 0) := by
  dsimp only
  rw [exampleA_observe_zero, exampleA_observe_one]
  norm_num [decodeTwoPoints, twoPointSlope, twoPointIntercept, decodeSizeStrain]

/-! ## Channel-level separation -/

/-- The unrestricted Williamson–Hall observation channel at a real abscissa. -/
noncomputable def whChannel : Channel WHParams ℝ ℝ where
  name := "xrd.williamsonHall"
  domain := Set.univ
  observe p x := p.observe x

/-- The two single-reflection-ambiguous points are separated at `x = 0`. This
is the channel-level counterpart of two-reflection decoding. -/
theorem whChannel_separates_examples : whChannel.Separates exampleA exampleB := by
  refine ⟨0, Set.mem_univ 0, ?_⟩
  change exampleA.observe 0 ≠ exampleB.observe 0
  rw [exampleA_observe_zero, exampleB_observe_zero]
  norm_num

/-- A separating-observation certificate for the two ambiguity witnesses. -/
noncomputable def whSeparatingCertificate :
    SeparatingObservationCertificate WHParams where
  left :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.two-reflection.input"
      artifactVersion := "xrd-v1"
      context := "isotropic-WH"
      provenance := "docs/XRD.md" }
  right :=
    { theory := "ChemGenealogy.XRD"
      statementId := "xrd.two-reflection.output"
      artifactVersion := "xrd-v1"
      context := "isotropic-WH"
      provenance := "docs/XRD.md" }
  system := { Obs := ℝ, Input := ℝ, channel := whChannel }
  premises := []
  θ₁ := exampleA
  θ₂ := exampleB
  premise_holds := by
    constructor <;> intro p hp <;> cases hp
  input := 0
  input_mem := Set.mem_univ 0
  separates := by
    change exampleA.observe 0 ≠ exampleB.observe 0
    rw [exampleA_observe_zero, exampleB_observe_zero]
    norm_num

/-! ## Definitional kind, form, and premise pins -/

/-- Kind pin: the single-reflection counterexample is a refutation certificate. -/
example : certificateKind (.refutation singleReflectionRefutation) = .refutation :=
  rfl

/-- Kind pin: the two-reflection decoder is distinguishability evidence. -/
example :
    certificateKind (.distinguishability (.decoder whDecoderCertificate)) =
      .distinguishability :=
  rfl

/-- Form pin: the decoder evidence keeps its decoder form. -/
example :
    DistinguishabilityCertificate.formTag (.decoder whDecoderCertificate) =
      "decoder" :=
  rfl

/-- Kind pin: the separating-observation evidence is distinguishability. -/
example :
    certificateKind
        (.distinguishability (.separatingObservation whSeparatingCertificate)) =
      .distinguishability :=
  rfl

/-- Form pin: the separating evidence is not relabelled as a decoder. -/
example :
    DistinguishabilityCertificate.formTag
        (.separatingObservation whSeparatingCertificate) =
      "separatingObservation" :=
  rfl

/-- Premise-ID pin used by the registry fragment. -/
example : premiseIDs singleReflectionPremises =
    ["xrd.premise.size.left", "xrd.premise.size.right",
     "xrd.premise.shapeFactor.left", "xrd.premise.shapeFactor.right",
     "xrd.premise.wavelength.left", "xrd.premise.wavelength.right"] :=
  rfl

/-- Premise-ID pin used by the registry fragment. -/
example : premiseIDs whDecoderPremises =
    ["xrd.premise.decoder.size.positive",
     "xrd.premise.decoder.shapeFactor.unit",
     "xrd.premise.decoder.wavelength.unit"] :=
  rfl

end WilliamsonHall
end Analytical
end ChemGenealogy
