/-
  ChemRelation — Proofs for the relation probe between TH-000015
  Competitive Inhibition (`COMP`) and TH-000018 Mixed Inhibition (`MIX`).

  The file proves, in order:

  * the definition-level parent identity
    `COMP.mixedRate V K S α β = MIX.rate V K S α β` (both interfaces use the
    same closed form `V·S/(α·K + β·S)`);
  * the competitive slice identity
    `COMP.competitiveRate V K S α = MIX.rate V K S α 1` and the identification
    with the right card's own `MIX.competitiveRate`;
  * the apparent-parameter identities `COMP.apparentVmax = MIX.apparentVmax`
    and `COMP.apparentKm = MIX.apparentKm`, hence agreement of the apparent
    pairs on the slice;
  * the exact difference formula
    `v_mix(β) − v_comp = V·S²·(1−β)/((αK+βS)(αK+S))`;
  * the exact parameter-slice criterion `v_mix(β) = v_comp ↔ β = 1` for
    `S > 0`, `β > 0`;
  * the two strict order regimes `0 < β < 1` and `1 < β`, hence strict
    distinguishability of the two rate laws off the competitive slice;
  * the `β → 1` limit `Tendsto (fun β => v_mix(β)) (𝓝 1) (𝓝 v_comp)`;
  * the shared half-saturation operational anchor at `S = αK`;
  * nonempty concrete witnesses at `(V,K,S,α,β) = (6,2,3,2,1)` and
    `(6,2,3,2,3)`, plus an inhabited bridge record.

  Every cross-theory comparison is stated through the explicit bridge record
  `ChemRelation.MatchedParameterBridge` and the slice predicate
  `ChemRelation.bridgePremise`; no bridge is a global axiom.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

noncomputable section

namespace ChemRelation

/-! ### Bridge projections and the definition-level parent identity -/

/-- The substrate component of the bridge premise. -/
theorem bridgePremise_S_pos {B : MatchedParameterBridge} {S β : ℝ}
    (h : bridgePremise B S β) : 0 < S := h.1

/-- The competitive-slice component of the bridge premise. -/
theorem bridgePremise_beta_eq_one {B : MatchedParameterBridge} {S β : ℝ}
    (h : bridgePremise B S β) : β = 1 := h.2

/-- **Definition-level parent identity.**  The left interface's mixed-inhibition
rate and the right interface's mixed-inhibition rate are the same closed form
`V·S/(α·K + β·S)` on the whole parameter space.  This is the shared parent law
from which the competitive slice is cut; on its own it is only a
definition-level relation. -/
theorem mixed_parent_identity (V K S α β : ℝ) :
    COMP.mixedRate V K S α β = MIX.rate V K S α β := rfl

/-- The left card's own specialization theorem, re-exported: the left
competitive rate is the left mixed rate at `β = 1`
(`COMP.competitiveRate_eq_mixedRate`). -/
theorem left_card_specialization (V K S α : ℝ) :
    COMP.competitiveRate V K S α = COMP.mixedRate V K S α 1 :=
  COMP.competitiveRate_eq_mixedRate V K S α

/-- The right card's own specialization theorem, re-exported: the right mixed
rate at `β = 1` is the right card's competitive form
(`MIX.rate_eq_competitive`). -/
theorem right_card_specialization (V K S α : ℝ) :
    MIX.rate V K S α 1 = MIX.competitiveRate V K S α :=
  MIX.rate_eq_competitive V K S α 1 rfl

/-- **Competitive slice identity via both cards' own declarations.**  The left
competitive rate equals the right mixed rate at `β = 1`.  The proof composes
the left card's `COMP.competitiveRate_eq_mixedRate`, the definition-level
parent identity `mixed_parent_identity`, so it explicitly passes through both
accepted interfaces rather than unfolding the two closed forms. -/
theorem leftRate_eq_rightRate_one (B : MatchedParameterBridge) (S : ℝ) :
    leftRate B S = rightRate B 1 S := by
  unfold leftRate rightRate
  rw [left_card_specialization]
  exact mixed_parent_identity B.V B.K S B.α 1

/-- The same slice identity written against the right card's own named
competitive rate form `MIX.competitiveRate`, using the right card's
`MIX.rate_eq_competitive` explicitly. -/
theorem leftRate_eq_rightCompetitive (B : MatchedParameterBridge) (S : ℝ) :
    leftRate B S = MIX.competitiveRate B.V B.K S B.α :=
  (leftRate_eq_rightRate_one B S).trans
    (right_card_specialization B.V B.K S B.α)

/-- **Slice identity under the full bridge premise.**  Under B1 (matched
`V`, `K`, `α`, shared `S > 0`) and B2 (`β = 1`), the left and right mapped
rates agree. -/
theorem slice_identity (B : MatchedParameterBridge) (S β : ℝ)
    (h : bridgePremise B S β) : leftRate B S = rightRate B β S := by
  have hβ : β = 1 := h.2
  subst hβ
  exact leftRate_eq_rightRate_one B S

/-! ### Apparent parameters -/

/-- The left and right apparent maximum velocities are the same function of
`(V, β)`: both are `V/β`. -/
theorem apparentVmax_identity (V β : ℝ) :
    COMP.apparentVmax V β = MIX.apparentVmax V β := rfl

/-- The left and right apparent Michaelis constants are the same function of
`(K, α, β)`: both are `α·K/β`. -/
theorem apparentKm_identity (K α β : ℝ) :
    COMP.apparentKm K α β = MIX.apparentKm K α β := rfl

/-- The mapped apparent maximum velocities agree on the competitive slice. -/
theorem leftApparentVmax_eq_rightApparentVmax (B : MatchedParameterBridge) :
    leftApparentVmax B = rightApparentVmax B := rfl

/-- The mapped apparent Michaelis constants agree on the competitive slice. -/
theorem leftApparentKm_eq_rightApparentKm (B : MatchedParameterBridge) :
    leftApparentKm B = rightApparentKm B := rfl

/-- **Shared half-saturation anchor.**  On the competitive slice both cards
identify the apparent Michaelis constant `α·K` as the half-saturation
substrate concentration and `V` as the maximum velocity: the left rate at
`α·K` equals `V/2`, and the right rate at the right card's apparent `K_m` at
`β = 1` equals `MIX.apparentVmax V 1 / 2 = V/2`. -/
theorem shared_half_saturation (B : MatchedParameterBridge) :
    leftRate B (leftApparentKm B) = rightRate B 1 (rightApparentKm B) ∧
      leftRate B (leftApparentKm B) = B.V / 2 := by
  constructor
  · have h := leftRate_eq_rightRate_one B (leftApparentKm B)
    have hkm : leftApparentKm B = rightApparentKm B := rfl
    rw [hkm] at h
    exact h
  · unfold leftRate leftApparentKm
    exact COMP.competitive_half_saturation B.V_pos B.K_pos B.α_pos

/-- The right card's half-saturation theorem transported to the slice: at
`S = α·K`, the right rate equals `V/2` because `MIX.apparentVmax V 1 = V`. -/
theorem right_half_saturation (B : MatchedParameterBridge) :
    rightRate B 1 (rightApparentKm B) = B.V / 2 := by
  have h := MIX.half_max_at_apparentKm B.V B.K B.α 1 B.V_pos B.K_pos B.α_pos
    (by norm_num : (0 : ℝ) < 1)
  unfold rightRate rightApparentKm
  simpa [MIX.apparentVmax, MIX.apparentKm] using h

/-! ### Exact difference and separation off the competitive slice -/

/-- **Difference formula.**  For positive `V`, `K`, `S`, `α`, `β`,
$$v_{\mathrm{mix}}(\beta)-v_{\mathrm{comp}}
  =\frac{V\,S^{2}\,(1-\beta)}{(\alpha K+\beta S)(\alpha K+S)}.$$
The sign is therefore controlled exactly by `1 - β`. -/
theorem rate_sub_rate (B : MatchedParameterBridge) (β S : ℝ)
    (hS : 0 < S) (hβ : 0 < β) :
    rightRate B β S - leftRate B S
      = B.V * S ^ 2 * (1 - β) /
          ((B.α * B.K + β * S) * (B.α * B.K + S)) := by
  have hV : 0 < B.V := B.V_pos
  have hK : 0 < B.K := B.K_pos
  have hα : 0 < B.α := B.α_pos
  unfold rightRate leftRate MIX.rate COMP.competitiveRate
  have h1 : B.α * B.K + β * S ≠ 0 := ne_of_gt (by positivity)
  have h2 : B.α * B.K + S ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- **Strict separation off the slice.**  If `S > 0`, `β > 0` and `β ≠ 1`,
the right mixed rate differs from the left competitive rate.  This is the
distinguishability statement: the rate observable separates the two laws
whenever the competitive slice condition fails. -/
theorem off_slice_separated (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) (hβne : β ≠ 1) :
    rightRate B β S ≠ leftRate B S := by
  have hV : 0 < B.V := B.V_pos
  have hK : 0 < B.K := B.K_pos
  have hα : 0 < B.α := B.α_pos
  intro h
  have hzero : rightRate B β S - leftRate B S = 0 := sub_eq_zero.mpr h
  have hdiff := rate_sub_rate B β S hS hβ
  rw [hzero] at hdiff
  have hden : (B.α * B.K + β * S) * (B.α * B.K + S) ≠ 0 :=
    ne_of_gt (by positivity)
  have hnum : B.V * S ^ 2 * (1 - β) = 0 := by
    rcases (div_eq_zero_iff.mp hdiff.symm) with h' | h'
    · exact h'
    · exact absurd h' hden
  have hVS : B.V * S ^ 2 ≠ 0 := ne_of_gt (by positivity)
  rcases mul_eq_zero.mp hnum with h' | h'
  · exact absurd h' hVS
  · exact hβne (by linarith)

/-- **Exact agreement criterion.**  For `S > 0` and `β > 0`, the right mixed
rate agrees with the left competitive rate at `S` if and only if `β = 1`.
Thus the competitive slice is exactly the agreement locus of the two rate
laws. -/
theorem agreement_iff (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) :
    rightRate B β S = leftRate B S ↔ β = 1 := by
  constructor
  · intro h
    by_contra hβne
    exact off_slice_separated B S β hS hβ hβne h
  · intro hβ
    subst hβ
    exact (leftRate_eq_rightRate_one B S).symm

/-- **Order regime `0 < β < 1`.**  Below the competitive slice the right
mixed rate is strictly larger than the left competitive rate at every
positive substrate concentration. -/
theorem off_slice_below (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) (hβ1 : β < 1) :
    leftRate B S < rightRate B β S := by
  have hV : 0 < B.V := B.V_pos
  have hK : 0 < B.K := B.K_pos
  have hα : 0 < B.α := B.α_pos
  have hdiff := rate_sub_rate B β S hS hβ
  have hpos : 0 < rightRate B β S - leftRate B S := by
    rw [hdiff]
    have h1b : 0 < 1 - β := by linarith
    have hnum : 0 < B.V * S ^ 2 * (1 - β) := mul_pos (by positivity) h1b
    have hden : 0 < (B.α * B.K + β * S) * (B.α * B.K + S) := by positivity
    exact div_pos hnum hden
  linarith

/-- **Order regime `1 < β`.**  Above the competitive slice the right mixed
rate is strictly smaller than the left competitive rate at every positive
substrate concentration. -/
theorem off_slice_above (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) (hβ1 : 1 < β) :
    rightRate B β S < leftRate B S := by
  have hV : 0 < B.V := B.V_pos
  have hK : 0 < B.K := B.K_pos
  have hα : 0 < B.α := B.α_pos
  have hdiff := rate_sub_rate B β S hS hβ
  have hneg : rightRate B β S - leftRate B S < 0 := by
    rw [hdiff]
    have h1b : 1 - β < 0 := by linarith
    have hnum : B.V * S ^ 2 * (1 - β) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) h1b
    have hden : 0 < (B.α * B.K + β * S) * (B.α * B.K + S) := by positivity
    exact div_neg_of_neg_of_pos hnum hden
  linarith

/-! ### The `β → 1` degeneration -/

/-- **Regime limit.**  For every positive bridge and every `S > 0`, the right
mixed rate tends to the left competitive rate as `β → 1`.  Combined with the
exact slice identity and the strict separation off the slice, this is an exact
parameter degeneration rather than a merely asymptotic approximation. -/
theorem tendsto_slice (B : MatchedParameterBridge) (S : ℝ) (hS : 0 < S) :
    Filter.Tendsto (fun β : ℝ => rightRate B β S) (nhds 1)
      (nhds (leftRate B S)) := by
  have hV : 0 < B.V := B.V_pos
  have hK : 0 < B.K := B.K_pos
  have hα : 0 < B.α := B.α_pos
  have hne : B.α * B.K + 1 * S ≠ 0 := ne_of_gt (by positivity)
  have hcont : ContinuousAt (fun β : ℝ => B.V * S / (B.α * B.K + β * S)) 1 := by
    apply ContinuousAt.div continuousAt_const
    · exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    · exact hne
  have hval : B.V * S / (B.α * B.K + 1 * S) = leftRate B S := by
    unfold leftRate COMP.competitiveRate
    rw [one_mul]
  have ht := hcont.tendsto
  rw [hval] at ht
  simpa [rightRate, MIX.rate] using ht

/-! ### Nonempty concrete witnesses -/

/-- The demo bridge satisfies the full bridge premise at `S = 3`, `β = 1`. -/
theorem demoBridge_premise : bridgePremise demoBridge 3 1 := by
  unfold bridgePremise CompetitiveSlice
  norm_num

/-- Concrete agreement witness under the bridge: at `V = 6`, `K = 2`,
`S = 3`, `α = 2`, both sides equal `18/7`. -/
theorem demoBridge_agreement :
    leftRate demoBridge 3 = rightRate demoBridge 1 3 :=
  leftRate_eq_rightRate_one demoBridge 3

/-- Direct concrete agreement of the two accepted interfaces at
`(V,K,S,α,β) = (6,2,3,2,1)`. -/
theorem witness_agreement :
    COMP.competitiveRate 6 2 3 2 = MIX.rate 6 2 3 2 1 := by
  norm_num [COMP.competitiveRate, MIX.rate]

/-- The common value in the witness is `18/7`. -/
theorem witness_common_value :
    COMP.competitiveRate 6 2 3 2 = 18 / 7 ∧
      MIX.rate 6 2 3 2 1 = 18 / 7 := by
  constructor <;> norm_num [COMP.competitiveRate, MIX.rate]

/-- Concrete off-slice witness: at `(V,K,S,α,β) = (6,2,3,2,3)` the right
mixed rate is `18/13`, while the left competitive rate is `18/7`. -/
theorem witness_values :
    MIX.rate 6 2 3 2 3 = 18 / 13 ∧
      COMP.competitiveRate 6 2 3 2 = 18 / 7 := by
  constructor <;> norm_num [COMP.competitiveRate, MIX.rate]

/-- The same numbers show strict separation: `18/13 ≠ 18/7`. -/
theorem witness_separation :
    MIX.rate 6 2 3 2 3 ≠ COMP.competitiveRate 6 2 3 2 := by
  norm_num [COMP.competitiveRate, MIX.rate]

/-- **Order check on the demo bridge at `β = 3 > 1`.**  The mixed rate
`18/13` is strictly smaller than the competitive rate `18/7`, instantiating
the `1 < β` regime of `off_slice_above`. -/
theorem demoBridge_above_slice :
    rightRate demoBridge 3 3 < leftRate demoBridge 3 := by
  unfold rightRate leftRate MIX.rate COMP.competitiveRate demoBridge
  norm_num

end ChemRelation
