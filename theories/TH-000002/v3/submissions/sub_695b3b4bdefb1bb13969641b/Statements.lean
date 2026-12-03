/-
  ChemRelation — Statements for the relation probe between TH-000002 (CI)
  and TH-000103 (SHG phase matching).

  `ChemRelation.ResultStatement` bundles the substantive content of the probe:
  * nonempty concrete witnesses on both sides (no vacuous implication);
  * the two zero-locus characterizations;
  * the two proved exclusion theorems: no polynomial bridge can make the CI
    gap squared proportional to the SHG intensity, and no polynomial bridge
    can align the CI degeneracy locus with the SHG zero-conversion locus.

  `ChemRelation.Result` is the primary declaration of the artifact.  Its
  verdict is recorded in `report.json` as `not_established` for the relation
  between the two theories: the artifact proves that the candidate algebraic
  bridges are impossible, not that the theories are "unrelated" (arbitrary
  non-algebraic bridges are excluded from the candidate space as
  unfalsifiable).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

noncomputable section

namespace ChemRelation

/-- The bundled result of this relation probe.

Every field refers to a concrete declaration of the two accepted interfaces
(`CI.*` / `SHG.*`) or to an explicit bridge predicate from
`Definitions.lean`; the structure is not an isolated `True`. -/
structure ResultStatement : Prop where
  /-- Left endpoint is inhabited and degenerate at the origin. -/
  left_degenerate_point : CI.gap 0 0 0 = 0
  /-- Left endpoint is inhabited with a nonzero gap. -/
  left_nonzero_point : CI.gap 0 1 0 = 2
  /-- Right endpoint is inhabited with a nonzero phase-matched value. -/
  right_phase_matched_point : SHG.shgIntensity 1 2 3 0 = 36
  /-- Right endpoint is inhabited at a zero-conversion point. -/
  right_mismatch_zero_point : SHG.shgIntensity 1 2 Real.pi 2 = 0
  /-- The CI degeneracy criterion of TH-000002, restated in the relation
  module. -/
  left_zero_characterization :
    ∀ a b d : ℝ, CI.gap a b d = 0 ↔ a = d ∧ b = 0
  /-- The SHG zero-conversion locus of TH-000103 at fixed nonzero mismatch. -/
  right_zero_characterization :
    ∀ (η I1 dk L : ℝ), dk ≠ 0 → η ≠ 0 → I1 ≠ 0 → L ≠ 0 →
      (SHG.shgIntensity η I1 L dk = 0 ↔ SHG.PhaseMismatchZero dk L)
  /-- **Exclusion theorem C2.**  No polynomial bridge with nonzero scale can
  make the CI gap squared proportional to the SHG intensity. -/
  no_proportional_identification :
    ∀ (B : CandidateBridge) (η I1 dk : ℝ), dk ≠ 0 → η ≠ 0 → I1 ≠ 0 →
      ¬ BridgePremise B η I1 dk
  /-- **Exclusion theorem C3.**  No polynomial bridge can align the CI
  degeneracy locus with the SHG zero-conversion locus. -/
  no_zero_locus_alignment :
    ∀ (B : CandidateBridge) (η I1 dk : ℝ), dk ≠ 0 → η ≠ 0 → I1 ≠ 0 →
      ¬ ZeroLocusIdentification B η I1 dk

/-- **Primary declaration.**  The bundled probe result for TH-000002 ×
TH-000103.  It records both endpoints' nonempty witnesses, both zero-locus
characterizations, and the two proved no-go theorems for the declared
candidate algebraic bridges. -/
theorem Result : ResultStatement where
  left_degenerate_point := left_degenerate_witness
  left_nonzero_point := left_nonzero_witness
  right_phase_matched_point := right_phase_matched_witness
  right_mismatch_zero_point := right_mismatch_zero_witness
  left_zero_characterization := left_degeneracy_criterion
  right_zero_characterization := fun η I1 dk L hdk hη hI1 hL =>
    shg_zero_iff η I1 dk L hdk hη hI1 hL
  no_proportional_identification := fun B η I1 dk hdk hη hI1 =>
    no_proportional_bridge B η I1 dk hdk hη hI1
  no_zero_locus_alignment := fun B η I1 dk hdk hη hI1 =>
    no_zero_locus_bridge B η I1 dk hdk hη hI1

/-- The left zero locus is a single point in the detuning/coupling plane:
the CI gap vanishes iff both splitting coordinates vanish.  This is the
compatibility-boundary statement used in the report. -/
theorem left_zero_locus_is_point (x y : ℝ) :
    CI.splittingGap x y = 0 ↔ x = 0 ∧ y = 0 :=
  splittingGap_eq_zero_iff x y

/-- The SHG zero locus is a discrete lattice (for `L ≠ 0`): the zeros are the
nonzero integer multiples of `π` in the phase variable.  This is the
compatibility-boundary statement used in the report. -/
theorem right_zero_locus_is_lattice (η I1 dk L : ℝ)
    (hdk : dk ≠ 0) (hη : η ≠ 0) (hI1 : I1 ≠ 0) (hL : L ≠ 0) :
    SHG.shgIntensity η I1 L dk = 0 ↔ SHG.PhaseMismatchZero dk L :=
  shg_zero_iff η I1 dk L hdk hη hI1 hL

/-- At phase matching the SHG intensity is nonzero for nonzero `L` and
nonzero `η I₁²`; the SHG zero locus is therefore disjoint from the
phase-matched maximum. -/
theorem phase_matched_not_zero (η I1 L : ℝ)
    (hη : η ≠ 0) (hI1 : I1 ≠ 0) (hL : L ≠ 0) :
    SHG.shgIntensity η I1 L 0 ≠ 0 := by
  rw [SHG.shgIntensity_matched]
  exact mul_ne_zero (mul_ne_zero hη (pow_ne_zero 2 hI1)) (pow_ne_zero 2 hL)

/-- A concrete nonempty witness pair spanning both sides of the probe:
the degenerate CI point `(a,b,d) = (0,0,0)` and the phase-matched SHG point
`(η,I₁,L,Δk) = (1,2,3,0)`. -/
theorem witness_pair :
    CI.gap 0 0 0 = 0 ∧ SHG.shgIntensity 1 2 3 0 = 36 :=
  ⟨left_degenerate_witness, right_phase_matched_witness⟩

end ChemRelation
