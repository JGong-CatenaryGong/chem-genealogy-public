/-
  ChemRelation — Statements for the relation probe between TH-000015
  Competitive Inhibition (`COMP`) and TH-000018 Mixed Inhibition (`MIX`).

  Verdict / 结论
  --------------
  The left card's competitive rate law is the exact `β = 1` parameter
  degeneration of the right card's mixed-inhibition rate law, with the two
  sides compared under the explicit matched-parameter bridge
  `ChemRelation.MatchedParameterBridge`.  The degeneration is not merely
  asymptotic:

  * on the slice `β = 1` the two rate functions are literally the same;
  * as `β → 1` the right rate tends to the left rate;
  * off the slice (`β > 0`, `β ≠ 1`) the two rates are strictly separated at
    every `S > 0`, with the exact order determined by `1 - β`.

  `ChemRelation.ResultStatement` bundles all clauses and
  `ChemRelation.Result` is the primary declaration of the artifact.  The
  artifact's `report.json` classifies the relation as `regimeLimit` (proved),
  not as a generic equivalence: the competitive law is a parameter regime of
  the mixed law, and the two are distinguishable outside that regime.

  Compatibility boundary / 相容性边界
  -----------------------------------
  The bridge is satisfiable (`ChemRelation.bridgePremise demoBridge 3 1`).
  The agreement locus is exactly the slice `β = 1`
  (`ChemRelation.agreement_iff`); the complement is the exclusion region
  (`ChemRelation.exclusion_point`, `ChemRelation.boundary_dichotomy`).
  At `S = 0` both rates vanish for every `β`, so the rate interface carries
  no information there; every strict statement is at `S > 0`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

noncomputable section

namespace ChemRelation

/-- The bundled result of this relation probe.

Every field refers to a concrete declaration of the two accepted interfaces
(`COMP.*` and `MIX.*`), to the explicit bridge record
`MatchedParameterBridge` / `bridgePremise`, or to a concrete numerical
witness.  The structure is not an isolated `True`: it contains the slice
identity, the apparent-parameter identifications, the half-saturation anchor,
the exact agreement criterion, both strict order regimes, strict separation
off the slice, the `β → 1` limit, and nonempty witnesses. -/
structure ResultStatement : Prop where
  /-- The bridge premise is inhabited by a concrete positive record. -/
  bridge_inhabited : bridgePremise demoBridge 3 1
  /-- **Slice identity under the bridge.**  With matched positive `V`, `K`,
  `α`, shared `S > 0` and `β = 1`, the left and right mapped rates agree. -/
  slice_identity :
    ∀ (B : MatchedParameterBridge) (S β : ℝ),
      bridgePremise B S β → leftRate B S = rightRate B β S
  /-- The left rate equals the right card's named competitive form. -/
  slice_identity_right :
    ∀ (B : MatchedParameterBridge) (S : ℝ),
      leftRate B S = MIX.competitiveRate B.V B.K S B.α
  /-- The two interfaces' mixed-inhibition parent laws are the same function. -/
  mixed_parent_identity :
    ∀ V K S α β : ℝ, COMP.mixedRate V K S α β = MIX.rate V K S α β
  /-- The left card's own specialization clause: its competitive rate is its
  mixed rate at `β = 1` (`COMP.competitiveRate_eq_mixedRate`). -/
  left_card_specialization :
    ∀ V K S α : ℝ, COMP.competitiveRate V K S α = COMP.mixedRate V K S α 1
  /-- The right card's own specialization clause: its mixed rate at `β = 1`
  is its competitive form (`MIX.rate_eq_competitive`). -/
  right_card_specialization :
    ∀ V K S α : ℝ, MIX.rate V K S α 1 = MIX.competitiveRate V K S α
  /-- The two interfaces' apparent maximum velocities are the same function. -/
  apparentVmax_identity :
    ∀ V β : ℝ, COMP.apparentVmax V β = MIX.apparentVmax V β
  /-- The two interfaces' apparent Michaelis constants are the same function. -/
  apparentKm_identity :
    ∀ K α β : ℝ, COMP.apparentKm K α β = MIX.apparentKm K α β
  /-- On the competitive slice the left and right apparent parameter pairs
  agree. -/
  apparent_slice_agreement :
    ∀ B : MatchedParameterBridge,
      leftApparentVmax B = rightApparentVmax B ∧
        leftApparentKm B = rightApparentKm B
  /-- Both cards' half-saturation anchors agree at `S = α·K`: the rate is
  `V/2` on both sides. -/
  shared_half_saturation :
    ∀ B : MatchedParameterBridge,
      leftRate B (leftApparentKm B) = rightRate B 1 (rightApparentKm B) ∧
        leftRate B (leftApparentKm B) = B.V / 2
  /-- **Exact agreement criterion.**  For `S > 0` and `β > 0`, the right
  mixed rate agrees with the left competitive rate at `S` iff `β = 1`. -/
  agreement_iff :
    ∀ (B : MatchedParameterBridge) (S β : ℝ), 0 < S → 0 < β →
      (rightRate B β S = leftRate B S ↔ β = 1)
  /-- Below the slice (`0 < β < 1`) the right rate is strictly larger. -/
  off_slice_below :
    ∀ (B : MatchedParameterBridge) (S β : ℝ), 0 < S → 0 < β → β < 1 →
      leftRate B S < rightRate B β S
  /-- Above the slice (`1 < β`) the right rate is strictly smaller. -/
  off_slice_above :
    ∀ (B : MatchedParameterBridge) (S β : ℝ), 0 < S → 0 < β → 1 < β →
      rightRate B β S < leftRate B S
  /-- **Strict separation off the slice.**  For `S > 0`, `β > 0`, `β ≠ 1`, the
  two rates differ, so the rate observable refutes the competitive-slice
  hypothesis. -/
  off_slice_separated :
    ∀ (B : MatchedParameterBridge) (S β : ℝ), 0 < S → 0 < β → β ≠ 1 →
      rightRate B β S ≠ leftRate B S
  /-- **Regime limit.**  The right rate tends to the left rate as `β → 1`. -/
  tendsto_slice :
    ∀ (B : MatchedParameterBridge) (S : ℝ), 0 < S →
      Filter.Tendsto (fun β : ℝ => rightRate B β S) (nhds 1)
        (nhds (leftRate B S))
  /-- Concrete slice witness: both accepted interfaces at
  `(V,K,S,α,β) = (6,2,3,2,1)` give the same value. -/
  witness_agreement :
    COMP.competitiveRate 6 2 3 2 = MIX.rate 6 2 3 2 1
  /-- The common witness value is `18/7`. -/
  witness_common_value :
    COMP.competitiveRate 6 2 3 2 = 18 / 7 ∧
      MIX.rate 6 2 3 2 1 = 18 / 7
  /-- Off-slice witness values: at `β = 3` the right rate is `18/13`, while
  the left competitive rate is `18/7`. -/
  witness_values :
    MIX.rate 6 2 3 2 3 = 18 / 13 ∧
      COMP.competitiveRate 6 2 3 2 = 18 / 7
  /-- The off-slice witness shows strict separation. -/
  witness_separation :
    MIX.rate 6 2 3 2 3 ≠ COMP.competitiveRate 6 2 3 2

/-- Standalone name for the right-card competitive-form identification, so the
result can be cited without going through the `ResultStatement` projection. -/
theorem slice_identity_right (B : MatchedParameterBridge) (S : ℝ) :
    leftRate B S = MIX.competitiveRate B.V B.K S B.α :=
  leftRate_eq_rightCompetitive B S

/-- Standalone name for the apparent-parameter agreement on the slice, so the
result can be cited without going through the `ResultStatement` projection. -/
theorem apparent_slice_agreement (B : MatchedParameterBridge) :
    leftApparentVmax B = rightApparentVmax B ∧
      leftApparentKm B = rightApparentKm B :=
  ⟨leftApparentVmax_eq_rightApparentVmax B, leftApparentKm_eq_rightApparentKm B⟩

/-- **Primary declaration.**  The bundled probe result for TH-000015 ×
TH-000018.  It certifies the exact competitive-slice degeneration, the
apparent-parameter and half-saturation agreement, the agreement iff `β = 1`
criterion, both strict order regimes, strict separation off the slice, the
`β → 1` limit, and nonempty numerical witnesses. -/
theorem Result : ResultStatement where
  bridge_inhabited := demoBridge_premise
  slice_identity := fun B S β h => slice_identity B S β h
  slice_identity_right := fun B S => slice_identity_right B S
  mixed_parent_identity := fun V K S α β => mixed_parent_identity V K S α β
  left_card_specialization := fun V K S α => left_card_specialization V K S α
  right_card_specialization := fun V K S α => right_card_specialization V K S α
  apparentVmax_identity := fun V β => apparentVmax_identity V β
  apparentKm_identity := fun K α β => apparentKm_identity K α β
  apparent_slice_agreement := fun B => apparent_slice_agreement B
  shared_half_saturation := fun B => shared_half_saturation B
  agreement_iff := fun B S β hS hβ => agreement_iff B S β hS hβ
  off_slice_below := fun B S β hS hβ hβ1 => off_slice_below B S β hS hβ hβ1
  off_slice_above := fun B S β hS hβ hβ1 => off_slice_above B S β hS hβ hβ1
  off_slice_separated := fun B S β hS hβ hβne =>
    off_slice_separated B S β hS hβ hβne
  tendsto_slice := fun B S hS => tendsto_slice B S hS
  witness_agreement := witness_agreement
  witness_common_value := witness_common_value
  witness_values := witness_values
  witness_separation := witness_separation

/-! ### Compatibility boundary and exclusion lemmas -/

/-- The bridge premise is exactly the pair (positive substrate, competitive
slice).  This is the compatibility boundary of every slice clause. -/
theorem compatibility_boundary (B : MatchedParameterBridge) (S β : ℝ) :
    bridgePremise B S β ↔ 0 < S ∧ β = 1 := Iff.rfl

/-- The exclusion region: at `S > 0`, `β > 0` and `β ≠ 1`, the two rate
readings differ. -/
theorem exclusion_point (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) (hβne : β ≠ 1) :
    rightRate B β S ≠ leftRate B S :=
  off_slice_separated B S β hS hβ hβne

/-- The competitive slice is exactly the unique agreement locus at a positive
substrate concentration. -/
theorem slice_is_unique_agreement (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) :
    rightRate B β S = leftRate B S ↔ β = 1 :=
  agreement_iff B S β hS hβ

/-- **Boundary dichotomy.**  At every positive substrate and positive `β`,
either `β = 1` and the two rates agree, or `β ≠ 1` and the two rates are
strictly separated.  There is no third possibility. -/
theorem boundary_dichotomy (B : MatchedParameterBridge) (S β : ℝ)
    (hS : 0 < S) (hβ : 0 < β) :
    (β = 1 ∧ rightRate B β S = leftRate B S) ∨
      (β ≠ 1 ∧ rightRate B β S ≠ leftRate B S) := by
  by_cases h : β = 1
  · refine Or.inl ⟨h, ?_⟩
    exact (agreement_iff B S β hS hβ).mpr h
  · exact Or.inr ⟨h, off_slice_separated B S β hS hβ h⟩

end ChemRelation
