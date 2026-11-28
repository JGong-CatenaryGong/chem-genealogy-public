/-
ChemGenealogy.Domains.Kinetics.Inhibition

Classical inhibition rate forms, apparent parameters, single-point
reparameterization ambiguity, and the declared pure-model scope for KIN-ID-01.

The unified mixed rate is

```text
mixedRate V K S alpha beta = V * S / (alpha * K + beta * S)
```

with competitive `beta = 1`, uncompetitive `alpha = 1`, and pure
noncompetitive `alpha = beta`. `alpha = 1 + [I]/Ki` and the inhibited case has
`alpha > 1`. The three pure models have different apparent-parameter pairs, but
a single inhibited rate does not identify which pair produced it.

Mixed, tight-binding, and substrate inhibition are deliberately outside this
file's pure-model scope. The corresponding non-model declarations below record
that boundary; they are not claims that those mechanisms do not exist.
-/
import Mathlib

namespace ChemGenealogy
namespace Kinetics

/-! ## The mixed rate and its three pure specializations -/

/-- Unified mixed inhibition rate. The denominator is totalized real division;
the theorems below state the positivity premises under which it is a chemical
rate. -/
noncomputable def mixedRate (V K S alpha beta : ℝ) : ℝ :=
  V * S / (alpha * K + beta * S)

/-- Competitive inhibition: `beta = 1`. -/
noncomputable def competitiveRate (V K S alpha : ℝ) : ℝ :=
  mixedRate V K S alpha 1

/-- Uncompetitive inhibition: `alpha = 1`. -/
noncomputable def uncompetitiveRate (V K S alpha : ℝ) : ℝ :=
  mixedRate V K S 1 alpha

/-- Pure noncompetitive inhibition: `alpha = beta`. -/
noncomputable def noncompetitiveRate (V K S alpha : ℝ) : ℝ :=
  mixedRate V K S alpha alpha

/-! ## Apparent parameters -/

/-- Apparent `(Vmax, Km)` pair of a pure inhibition model. -/
structure ApparentParameters where
  Vmax : ℝ
  Km : ℝ

/-- Competitive apparent parameters `(V, alpha * K)`. -/
noncomputable def competitiveApparent (V K alpha : ℝ) : ApparentParameters where
  Vmax := V
  Km := alpha * K

/-- Pure noncompetitive apparent parameters `(V / alpha, K)`. -/
noncomputable def noncompetitiveApparent (V K alpha : ℝ) : ApparentParameters where
  Vmax := V / alpha
  Km := K

/-- Uncompetitive apparent parameters `(V / alpha, K / alpha)`. -/
noncomputable def uncompetitiveApparent (V K alpha : ℝ) : ApparentParameters where
  Vmax := V / alpha
  Km := K / alpha

/-- Component pins for the three apparent-parameter pairs. -/
theorem apparentParameterPins (V K alpha : ℝ) :
    (competitiveApparent V K alpha).Vmax = V ∧
      (competitiveApparent V K alpha).Km = alpha * K ∧
        (noncompetitiveApparent V K alpha).Vmax = V / alpha ∧
          (noncompetitiveApparent V K alpha).Km = K ∧
            (uncompetitiveApparent V K alpha).Vmax = V / alpha ∧
              (uncompetitiveApparent V K alpha).Km = K / alpha := by
  simp [competitiveApparent, noncompetitiveApparent, uncompetitiveApparent]

/-! ## The three rate forms -/

/-- Competitive rate form `v = V * S / (alpha * K + S)`. -/
theorem competitiveRate_eq_form (V K S alpha : ℝ) :
    competitiveRate V K S alpha = V * S / (alpha * K + S) := by
  simp [competitiveRate, mixedRate]

/-- Uncompetitive rate form `v = V * S / (K + alpha * S)`. -/
theorem uncompetitiveRate_eq_form (V K S alpha : ℝ) :
    uncompetitiveRate V K S alpha = V * S / (K + alpha * S) := by
  simp [uncompetitiveRate, mixedRate]

/-- Pure noncompetitive rate form `v = (V / alpha) * S / (K + S)`. The division
by `alpha` is an apparent-parameter reparameterization and needs `alpha ≠ 0`. -/
theorem noncompetitiveRate_eq_form {V K S alpha : ℝ} (halpha : alpha ≠ 0)
    (hKS : K + S ≠ 0) :
    noncompetitiveRate V K S alpha = (V / alpha) * S / (K + S) := by
  unfold noncompetitiveRate mixedRate
  rw [show alpha * K + alpha * S = alpha * (K + S) by ring]
  rw [div_eq_div_iff (mul_ne_zero halpha hKS) hKS]
  field_simp [halpha]
  ring

/-- Competitive rate expressed through its apparent parameters. -/
theorem competitiveRate_apparent (V K S alpha : ℝ) :
    competitiveRate V K S alpha =
      (competitiveApparent V K alpha).Vmax * S /
        ((competitiveApparent V K alpha).Km + S) := by
  simp [competitiveRate, mixedRate, competitiveApparent]

/-- Pure noncompetitive rate expressed through its apparent parameters. -/
theorem noncompetitiveRate_apparent {V K S alpha : ℝ} (halpha : alpha ≠ 0)
    (hKS : K + S ≠ 0) :
    noncompetitiveRate V K S alpha =
      (noncompetitiveApparent V K alpha).Vmax * S /
        ((noncompetitiveApparent V K alpha).Km + S) := by
  unfold noncompetitiveRate mixedRate noncompetitiveApparent
  rw [show alpha * K + alpha * S = alpha * (K + S) by ring]
  rw [div_eq_div_iff (mul_ne_zero halpha hKS) hKS]
  field_simp [halpha]
  ring

/-- Uncompetitive rate expressed through its apparent parameters. -/
theorem uncompetitiveRate_apparent {V K S alpha : ℝ} (halpha : alpha ≠ 0) :
    uncompetitiveRate V K S alpha =
      (uncompetitiveApparent V K alpha).Vmax * S /
        ((uncompetitiveApparent V K alpha).Km + S) := by
  unfold uncompetitiveRate mixedRate uncompetitiveApparent
  field_simp [halpha]
  ring

/-! ## Inhibition parameter points -/

/-- A substrate/inhibitor condition for the pure inhibition models. -/
structure InhibitionParameters where
  V : ℝ
  K : ℝ
  S : ℝ
  alpha : ℝ

/-- The declared inhibited domain: positive baseline parameters and `alpha > 1`. -/
def InhibitionParameters.Positive (p : InhibitionParameters) : Prop :=
  0 < p.V ∧ 0 < p.K ∧ 0 < p.S ∧ 1 < p.alpha

/-- Competitive rate at a parameter point. -/
noncomputable def competitiveRateOf (p : InhibitionParameters) : ℝ :=
  competitiveRate p.V p.K p.S p.alpha

/-- Pure noncompetitive rate at a parameter point. -/
noncomputable def noncompetitiveRateOf (p : InhibitionParameters) : ℝ :=
  noncompetitiveRate p.V p.K p.S p.alpha

/-- Uncompetitive rate at a parameter point. -/
noncomputable def uncompetitiveRateOf (p : InhibitionParameters) : ℝ :=
  uncompetitiveRate p.V p.K p.S p.alpha

/-- The three pure rate forms under the declared inhibited-domain premises. -/
theorem inhibition_rate_forms (p : InhibitionParameters) (hp : p.Positive) :
    competitiveRateOf p = p.V * p.S / (p.alpha * p.K + p.S) ∧
      noncompetitiveRateOf p = (p.V / p.alpha) * p.S / (p.K + p.S) ∧
        uncompetitiveRateOf p = p.V * p.S / (p.K + p.alpha * p.S) := by
  rcases hp with ⟨hV, hK, hS, halpha⟩
  have hane : p.alpha ≠ 0 := by linarith
  constructor
  · simp [competitiveRateOf, competitiveRate, mixedRate]
  constructor
  · exact noncompetitiveRate_eq_form hane (by linarith)
  · simp [uncompetitiveRateOf, uncompetitiveRate, mixedRate]

/-- The three apparent-parameter rate forms under the declared premises. -/
theorem inhibition_apparent_rate_forms (p : InhibitionParameters) (hp : p.Positive) :
    competitiveRateOf p =
      (competitiveApparent p.V p.K p.alpha).Vmax * p.S /
        ((competitiveApparent p.V p.K p.alpha).Km + p.S) ∧
      noncompetitiveRateOf p =
        (noncompetitiveApparent p.V p.K p.alpha).Vmax * p.S /
          ((noncompetitiveApparent p.V p.K p.alpha).Km + p.S) ∧
        uncompetitiveRateOf p =
          (uncompetitiveApparent p.V p.K p.alpha).Vmax * p.S /
            ((uncompetitiveApparent p.V p.K p.alpha).Km + p.S) := by
  rcases hp with ⟨hV, hK, hS, halpha⟩
  have hane : p.alpha ≠ 0 := by linarith
  constructor
  · exact competitiveRate_apparent p.V p.K p.S p.alpha
  constructor
  · exact noncompetitiveRate_apparent hane (by linarith)
  · exact uncompetitiveRate_apparent hane

/-! ## Pairwise separation in the apparent-parameter channel -/

/-- A positive number is not equal to itself divided by an `alpha > 1`. -/
theorem ne_div_self_of_one_lt {x alpha : ℝ} (hx : 0 < x) (halpha : 1 < alpha) :
    x ≠ x / alpha := by
  intro h
  have hane : alpha ≠ 0 := by linarith
  have hmul : x * alpha = x := by
    field_simp [hane] at h
    linarith
  have hpos : 0 < x * (alpha - 1) := mul_pos hx (by linarith)
  nlinarith

/-- Competitive and pure noncompetitive apparent parameters differ for positive
`V` and `alpha > 1`. -/
theorem competitiveApparent_ne_noncompetitiveApparent {V K alpha : ℝ}
    (hV : 0 < V) (halpha : 1 < alpha) :
    competitiveApparent V K alpha ≠ noncompetitiveApparent V K alpha := by
  intro h
  exact ne_div_self_of_one_lt hV halpha (congrArg ApparentParameters.Vmax h)

/-- Competitive and uncompetitive apparent parameters differ for positive `V`
and `alpha > 1`. -/
theorem competitiveApparent_ne_uncompetitiveApparent {V K alpha : ℝ}
    (hV : 0 < V) (halpha : 1 < alpha) :
    competitiveApparent V K alpha ≠ uncompetitiveApparent V K alpha := by
  intro h
  exact ne_div_self_of_one_lt hV halpha (congrArg ApparentParameters.Vmax h)

/-- Pure noncompetitive and uncompetitive apparent parameters differ for
positive `K` and `alpha > 1`. -/
theorem noncompetitiveApparent_ne_uncompetitiveApparent {V K alpha : ℝ}
    (hK : 0 < K) (halpha : 1 < alpha) :
    noncompetitiveApparent V K alpha ≠ uncompetitiveApparent V K alpha := by
  intro h
  exact ne_div_self_of_one_lt hK halpha (congrArg ApparentParameters.Km h)

/-! ## Single-point reparameterization ambiguity -/

/-- The three pure mechanism tags considered by this bundle. -/
inductive MechanismTag where
  | competitive
  | uncompetitive
  | noncompetitive
  deriving DecidableEq, Repr

/-- Evaluate the pure rate associated with a mechanism tag. -/
noncomputable def rateAt (tag : MechanismTag) (V K S alpha : ℝ) : ℝ :=
  match tag with
  | .competitive => competitiveRate V K S alpha
  | .uncompetitive => uncompetitiveRate V K S alpha
  | .noncompetitive => noncompetitiveRate V K S alpha

/-- One tagged mechanism at one substrate/inhibitor condition. -/
structure SinglePointRecord where
  V : ℝ
  K : ℝ
  S : ℝ
  alpha : ℝ
  tag : MechanismTag

/-- The rate observed at a single-point record. -/
noncomputable def SinglePointRecord.rate (r : SinglePointRecord) : ℝ :=
  rateAt r.tag r.V r.K r.S r.alpha

/-- Two tagged records at the same substrate/inhibitor condition. -/
structure SinglePointPair where
  left : SinglePointRecord
  right : SinglePointRecord

/-- The two records produce the same single-point rate. -/
noncomputable def sameSinglePointRate (δ : SinglePointPair) : Prop :=
  δ.left.rate = δ.right.rate

/-- The two records carry the same mechanism tag. -/
def sameMechanismTag (δ : SinglePointPair) : Prop :=
  δ.left.tag = δ.right.tag

/-- The explicit witness: competitive `alpha = 3` and uncompetitive
`alpha = 3` at `V = 2`, `K = 1`, `S = 1`. -/
def singlePointAmbiguityWitness : SinglePointPair where
  left := { V := 2, K := 1, S := 1, alpha := 3, tag := .competitive }
  right := { V := 2, K := 1, S := 1, alpha := 3, tag := .uncompetitive }

/-- The explicit witness produces the common rate `1/2`. -/
theorem singlePointAmbiguityWitness_sameRate :
    sameSinglePointRate singlePointAmbiguityWitness := by
  unfold sameSinglePointRate SinglePointRecord.rate singlePointAmbiguityWitness rateAt
  norm_num [competitiveRate, uncompetitiveRate, mixedRate]

/-- The explicit witness carries distinct mechanism tags. -/
theorem singlePointAmbiguityWitness_tagsDiffer :
    ¬ sameMechanismTag singlePointAmbiguityWitness := by
  unfold sameMechanismTag singlePointAmbiguityWitness
  decide

/-- **Object-level single-point ambiguity.** The matched rate and the distinct
tags are both exhibited by the same witness. -/
theorem singlePointAmbiguity_refutes :
    sameSinglePointRate singlePointAmbiguityWitness ∧
      ¬ sameMechanismTag singlePointAmbiguityWitness :=
  ⟨singlePointAmbiguityWitness_sameRate, singlePointAmbiguityWitness_tagsDiffer⟩

/-- The explicit three-model witness at `V = 2`, `K = 1`, `S = 1`:
competitive and uncompetitive with `alpha = 3`, pure noncompetitive with
`alpha = 2`, all at rate `1/2`. -/
theorem singlePoint_three_models_agree :
    competitiveRate 2 1 1 3 = (1 / 2 : ℝ) ∧
      uncompetitiveRate 2 1 1 3 = (1 / 2 : ℝ) ∧
        noncompetitiveRate 2 1 1 2 = (1 / 2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [competitiveRate, mixedRate]
  · norm_num [uncompetitiveRate, mixedRate]
  · norm_num [noncompetitiveRate, mixedRate]

/-! ## General positive-rate existence -/

/-- A target single-point rate below the uninhibited baseline. The strict bound
`v < V * S / (K + S)` is exactly what makes `alpha > 1` available. -/
structure SinglePointTarget where
  V : ℝ
  K : ℝ
  S : ℝ
  v : ℝ

/-- The declared positive-rate domain of the single-point existence theorem. -/
def SinglePointTarget.Admissible (t : SinglePointTarget) : Prop :=
  0 < t.V ∧ 0 < t.K ∧ 0 < t.S ∧ 0 < t.v ∧ t.v < t.V * t.S / (t.K + t.S)

/-- For any positive inhibited target below the baseline, some competitive
`alpha > 1` reproduces it. -/
theorem exists_competitive_alpha (t : SinglePointTarget) (ht : t.Admissible) :
    ∃ alpha, 1 < alpha ∧ competitiveRate t.V t.K t.S alpha = t.v := by
  rcases ht with ⟨hV, hK, hS, hv, hlt⟩
  refine ⟨t.S * (t.V - t.v) / (t.v * t.K), ?_, ?_⟩
  · have hKS : 0 < t.K + t.S := by linarith
    have hmul : t.v * (t.K + t.S) < t.V * t.S := by
      have h := (lt_div_iff₀ hKS).mp hlt
      linarith
    have hvK : 0 < t.v * t.K := mul_pos hv hK
    rw [lt_div_iff₀ hvK]
    nlinarith
  · unfold competitiveRate mixedRate
    simp only [one_mul]
    have hden : t.S * (t.V - t.v) / (t.v * t.K) * t.K + t.S = t.V * t.S / t.v := by
      field_simp [ne_of_gt hv, ne_of_gt hK]
      ring
    rw [hden]
    field_simp [ne_of_gt hv, ne_of_gt hV, ne_of_gt hS]

/-- For any positive inhibited target below the baseline, some uncompetitive
`alpha > 1` reproduces it. -/
theorem exists_uncompetitive_alpha (t : SinglePointTarget) (ht : t.Admissible) :
    ∃ alpha, 1 < alpha ∧ uncompetitiveRate t.V t.K t.S alpha = t.v := by
  rcases ht with ⟨hV, hK, hS, hv, hlt⟩
  refine ⟨(t.V * t.S / t.v - t.K) / t.S, ?_, ?_⟩
  · have hKS : 0 < t.K + t.S := by linarith
    have hmul : t.v * (t.K + t.S) < t.V * t.S := by
      have h := (lt_div_iff₀ hKS).mp hlt
      linarith
    have hVS : t.K + t.S < t.V * t.S / t.v := by
      rw [lt_div_iff₀ hv]
      nlinarith
    rw [lt_div_iff₀ hS]
    nlinarith
  · unfold uncompetitiveRate mixedRate
    simp only [one_mul]
    have hden : t.K + (t.V * t.S / t.v - t.K) / t.S * t.S = t.V * t.S / t.v := by
      field_simp [ne_of_gt hS]
      ring
    rw [hden]
    field_simp [ne_of_gt hv, ne_of_gt hV, ne_of_gt hS]

/-- For any positive inhibited target below the baseline, some pure
noncompetitive `alpha > 1` reproduces it. -/
theorem exists_noncompetitive_alpha (t : SinglePointTarget) (ht : t.Admissible) :
    ∃ alpha, 1 < alpha ∧ noncompetitiveRate t.V t.K t.S alpha = t.v := by
  rcases ht with ⟨hV, hK, hS, hv, hlt⟩
  refine ⟨t.V * t.S / (t.v * (t.K + t.S)), ?_, ?_⟩
  · have hKS : 0 < t.K + t.S := by linarith
    have hmul : t.v * (t.K + t.S) < t.V * t.S := by
      have h := (lt_div_iff₀ hKS).mp hlt
      linarith
    have hdenpos : 0 < t.v * (t.K + t.S) := mul_pos hv hKS
    rw [lt_div_iff₀ hdenpos]
    nlinarith
  · unfold noncompetitiveRate mixedRate
    have hden : t.V * t.S / (t.v * (t.K + t.S)) * t.K +
        t.V * t.S / (t.v * (t.K + t.S)) * t.S = t.V * t.S / t.v := by
      field_simp [ne_of_gt hv, ne_of_gt hK, ne_of_gt hS]
      ring
    rw [hden]
    field_simp [ne_of_gt hv, ne_of_gt hV, ne_of_gt hS]

/-- General positive-rate reparameterization ambiguity: every positive target
below the uninhibited baseline is realizable by an `alpha > 1` in each pure
model. This is a statement about reparameterization, not about shared molecular
parameters. -/
theorem exists_alpha_all_models (t : SinglePointTarget) (ht : t.Admissible) :
    (∃ alpha, 1 < alpha ∧ competitiveRate t.V t.K t.S alpha = t.v) ∧
      (∃ alpha, 1 < alpha ∧ uncompetitiveRate t.V t.K t.S alpha = t.v) ∧
        (∃ alpha, 1 < alpha ∧ noncompetitiveRate t.V t.K t.S alpha = t.v) :=
  ⟨exists_competitive_alpha t ht, exists_uncompetitive_alpha t ht,
    exists_noncompetitive_alpha t ht⟩

/-! ## Explicit non-model scope -/

/-- The declared inhibition regimes, including the three excluded non-models. -/
inductive InhibitionRegime where
  | competitive
  | uncompetitive
  | noncompetitive
  | mixed
  | tightBinding
  | substrate
  deriving DecidableEq, Repr

/-- The pure-model predicate. The three excluded regimes are not pure instances. -/
def InhibitionRegime.isPure : InhibitionRegime → Prop
  | .competitive => True
  | .uncompetitive => True
  | .noncompetitive => True
  | .mixed => False
  | .tightBinding => False
  | .substrate => False

/-- The declared pure-model list. -/
def pureRegimes : List InhibitionRegime :=
  [.competitive, .uncompetitive, .noncompetitive]

/-- Mixed inhibition is not one of the declared pure models. -/
theorem mixed_not_in_pureRegimes : .mixed ∉ pureRegimes := by
  decide

/-- Tight-binding inhibition is not one of the declared pure models. -/
theorem tightBinding_not_in_pureRegimes : .tightBinding ∉ pureRegimes := by
  decide

/-- Substrate inhibition is not one of the declared pure models. -/
theorem substrate_not_in_pureRegimes : .substrate ∉ pureRegimes := by
  decide

/-- The mixed regime does not satisfy the pure-model predicate. -/
theorem mixed_not_pure : ¬ InhibitionRegime.mixed.isPure := by
  simp [InhibitionRegime.isPure]

/-- The tight-binding regime does not satisfy the pure-model predicate. -/
theorem tightBinding_not_pure : ¬ InhibitionRegime.tightBinding.isPure := by
  simp [InhibitionRegime.isPure]

/-- The substrate-inhibition regime does not satisfy the pure-model predicate. -/
theorem substrate_not_pure : ¬ InhibitionRegime.substrate.isPure := by
  simp [InhibitionRegime.isPure]

/-- The apparent-parameter observation of a tagged mechanism at a single point.
This is the parameter channel used by the separation evidence. -/
structure ApparentPoint where
  V : ℝ
  K : ℝ
  alpha : ℝ
  tag : MechanismTag

/-- The apparent-parameter pair associated with a tagged point. -/
noncomputable def apparentOf (p : ApparentPoint) : ApparentParameters :=
  match p.tag with
  | .competitive => competitiveApparent p.V p.K p.alpha
  | .uncompetitive => uncompetitiveApparent p.V p.K p.alpha
  | .noncompetitive => noncompetitiveApparent p.V p.K p.alpha

end Kinetics
end ChemGenealogy
