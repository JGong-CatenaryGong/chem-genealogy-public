/-
  ChemRelation — statements.

  Primary declaration: `ChemRelation.Result`.

  Relation under study: TH-000101 (Kramers–Kronig causal optical-response relations,
  namespace `KKR`) versus TH-000103 (Phase-matched second-harmonic generation,
  namespace `SHG`).

  The relation is a **regime limit**: the right card states its intensity law for a
  «lossless second-order medium» and declares that the law fails once «absorption»
  becomes significant.  Reading that lossless regime on the left card's response
  (bridge premise B1, `ChemRelation.losslessRegime`: the absorption part `χ''` vanishes
  at every real frequency) shows that inside the left card's model class the lossless
  regime degenerates to a single point — the trivial response.  The two cards can be
  jointly instantiated only on a medium whose causal linear response vanishes on the
  whole real frequency axis.
-/
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open Filter MeasureTheory intervalIntegral Complex

/-! ### Primary declaration -/

/-- **Primary declaration of the relation.**

`ChemRelation.Result` states, in one conjunction, that

1. **(R1) exact characterisation of the joint regime.**  For a susceptibility in the
   right card's lossless regime (bridge B1), the left card's bare Kramers–Kronig
   relations hold **if and only if** the susceptibility vanishes on the whole real
   frequency axis.
2. **(R2) both sectors of the left card collapse.**  In the joint regime both Card
   relations `KKR.CardEvenRelation` / `KKR.CardOddRelation` hold, the dispersion part is
   even, the absorption part is odd, and both parts vanish identically.
3. **(R3) the same collapse through the left card's primary theorem.**  The dispersion
   part of a lossless Kramers–Kronig susceptibility equals that of the trivial response,
   by `KKR.dispersion_determined_by_absorption`.
4. **(R4) the right card's packaged theorem** (`SHG.shg_theorem`) holds, so the right
   card's law is available on the joint regime.
5. **(R5) phase matching on the joint regime.**  At `Δk = 0` the right card's intensity
   law gives `I₂ = η I₁² L²`, and the medium carrying it has vanishing linear dispersion.
6. **(R6) mismatch zero locus on the joint regime.**  At `Δk L / 2 = mπ`, `m ≠ 0`, the
   right card's conversion vanishes, and again the medium has vanishing linear dispersion.
7. **(R7) exclusion point.**  No lossless Kramers–Kronig susceptibility has nonzero
   dispersion.
8. **(R8) non-empty concrete witness.**  The trivial response satisfies every hypothesis
   of the joint regime. -/
theorem Result :
    -- (R1) lossless regime + Kramers–Kronig ⟺ trivial response
    (∀ χ : KKR.Susceptibility, losslessRegime χ →
        (KKR.BareKramersKronig χ ↔ ∀ ω : ℝ, χ.chi (ω : ℂ) = 0)) ∧
    -- (R2) both Card sectors hold and both parts vanish
    (∀ χ : KKR.Susceptibility, losslessRegime χ → KKR.BareKramersKronig χ →
        KKR.CardEvenRelation χ ∧ KKR.CardOddRelation χ ∧
          KKR.EvenDispersion χ ∧ KKR.OddAbsorption χ ∧
          ∀ ω : ℝ, χ.chi_re ω = 0 ∧ χ.chi_im ω = 0) ∧
    -- (R3) the collapse read through the left card's primary uniqueness theorem
    (∀ χ : KKR.Susceptibility, losslessRegime χ → KKR.BareKramersKronig χ →
        ∀ ω : ℝ, χ.chi_re ω = zeroSusceptibility.chi_re ω) ∧
    -- (R4) the right card's packaged theorem
    (SHG.PhaseMatchingStatement ∧ SHG.ZeroLocusStatement ∧ SHG.MismatchBoundStatement ∧
      SHG.DeltaKStatement ∧ SHG.QuadraticGrowthStatement ∧ SHG.NontrivialityStatement) ∧
    -- (R5) phase matching of the right card on a lossless Kramers–Kronig medium
    (∀ (χ : KKR.Susceptibility) (eta I1 L k1 k2 : ℝ), losslessRegime χ →
        KKR.BareKramersKronig χ → phaseMatched k1 k2 →
        SHG.shgIntensity eta I1 L (SHG.deltaK k1 k2) = eta * I1 ^ 2 * L ^ 2 ∧
          ∀ ω : ℝ, χ.chi_re ω = 0) ∧
    -- (R6) mismatch zero locus of the right card on a lossless Kramers–Kronig medium
    (∀ (χ : KKR.Susceptibility) (eta I1 dk L : ℝ), losslessRegime χ →
        KKR.BareKramersKronig χ → dk ≠ 0 → SHG.PhaseMismatchZero dk L →
        SHG.shgIntensity eta I1 L dk = 0 ∧ ∀ ω : ℝ, χ.chi_re ω = 0) ∧
    -- (R7) exclusion point
    (¬ ∃ χ : KKR.Susceptibility, losslessRegime χ ∧ KKR.BareKramersKronig χ ∧
        χ.chi_re 0 ≠ 0) ∧
    -- (R8) non-empty concrete witness of the joint regime
    (losslessRegime zeroSusceptibility ∧ KKR.BareKramersKronig zeroSusceptibility ∧
      KKR.CausalAnalyticData zeroSusceptibility ∧ KKR.ConjugateSymmetry zeroSusceptibility ∧
      KKR.EvenDispersion zeroSusceptibility ∧ KKR.OddAbsorption zeroSusceptibility ∧
      KKR.CardEvenRelation zeroSusceptibility ∧ KKR.CardOddRelation zeroSusceptibility) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lossless_bareKK_iff_trivial
  · intro χ h hb
    have hcard : KKR.CardEvenRelation χ ∧ KKR.CardOddRelation χ :=
      (KKR.bareKramersKronig_iff_card_relations χ).mp hb
    refine ⟨hcard.1, hcard.2, evenDispersion_of_lossless_bareKK χ h hb,
      oddAbsorption_of_lossless χ h,
      fun ω => ⟨chi_re_eq_zero_of_lossless_bareKK χ h hb ω, h ω⟩⟩
  · intro χ h hb ω
    exact chi_re_eq_zero_of_lossless_via_dispersion_uniqueness χ h hb ω
  · exact SHG.shg_theorem
  · intro χ eta I1 L k1 k2 h hb hm
    unfold phaseMatched mismatchOf at hm
    refine ⟨SHG.shgIntensity_of_deltaK_zero eta I1 L k1 k2 hm, ?_⟩
    intro ω
    exact chi_re_eq_zero_of_lossless_bareKK χ h hb ω
  · intro χ eta I1 dk L h hb hdk hz
    refine ⟨SHG.shgIntensity_zero_of_phaseMismatchZero eta I1 dk L hdk hz, ?_⟩
    intro ω
    exact chi_re_eq_zero_of_lossless_bareKK χ h hb ω
  · exact no_lossless_bareKK_nonzero_dispersion
  · exact ⟨zeroSusceptibility_lossless, zeroSusceptibility_bareKK,
      zeroSusceptibility_causalAnalyticData, zeroSusceptibility_conjugateSymmetry,
      zeroSusceptibility_evenDispersion, zeroSusceptibility_oddAbsorption,
      zeroSusceptibility_cardRelations.1, zeroSusceptibility_cardRelations.2⟩

/-! ### Compatibility-boundary and exclusion-point lemmas -/

/-- **Exclusion point for bridge B1.**  A lossless causal medium with nonzero dispersion
does not exist inside the left card's model class. -/
theorem boundary_lossless_nonzero_dispersion_excluded :
    ¬ ∃ χ : KKR.Susceptibility, losslessRegime χ ∧ KKR.BareKramersKronig χ ∧ χ.chi_re 0 ≠ 0 :=
  no_lossless_bareKK_nonzero_dispersion

/-- **The naive lossless medium with a refractive index is refuted** by the left card:
`constDispersionSusceptibility` (`χ' ≡ 1`, `χ'' ≡ 0`) is lossless in the sense of bridge B1
but violates the left card's bare Kramers–Kronig relations. -/
theorem boundary_constDispersion_not_bareKK :
    ¬ KKR.BareKramersKronig constDispersionSusceptibility :=
  not_bareKK_constDispersion

/-- **Bridge B1 alone is not the source of the collapse.**  Losslessness by itself does not
force the trivial response; it is the Kramers–Kronig relations of the left card that do.
This shows the exclusion point is a genuine consequence of the left card, not an artefact
of the definition of `losslessRegime`. -/
theorem boundary_lossless_alone_not_trivial :
    ∃ χ : KKR.Susceptibility, losslessRegime χ ∧ ¬ (∀ ω : ℝ, χ.chi (ω : ℂ) = 0) :=
  lossless_does_not_imply_trivial

/-- **Boundary of the right card's observable.**  The sign of the wave-vector mismatch is
not observable in `SHG.shgIntensity`. -/
theorem boundary_mismatch_sign_unobservable (eta I1 L dk : ℝ) :
    SHG.shgIntensity eta I1 L (-dk) = SHG.shgIntensity eta I1 L dk :=
  shgIntensity_even_mismatch eta I1 L dk

/-- The sign of the propagation length is not observable in `SHG.shgIntensity` either. -/
theorem boundary_length_sign_unobservable (eta I1 L dk : ℝ) :
    SHG.shgIntensity eta I1 (-L) dk = SHG.shgIntensity eta I1 L dk :=
  shgIntensity_even_length eta I1 L dk

/-- **Parity comparison of the two cards.**  In the joint regime the left card's response
splits into an even dispersion sector and an odd absorption sector, while the right card's
observable is even in the mismatch: the mismatch sign is not recoverable from `I₂`, whereas
the absorption sector's sign structure is fixed by the left card. -/
theorem boundary_parity_comparison (χ : KKR.Susceptibility) (h : losslessRegime χ)
    (hb : KKR.BareKramersKronig χ) (eta I1 L dk : ℝ) :
    KKR.EvenDispersion χ ∧ KKR.OddAbsorption χ ∧
      SHG.shgIntensity eta I1 L (-dk) = SHG.shgIntensity eta I1 L dk :=
  ⟨evenDispersion_of_lossless_bareKK χ h hb, oddAbsorption_of_lossless χ h,
    shgIntensity_even_mismatch eta I1 L dk⟩

/-! ### Concrete non-empty witnesses -/

/-- **Witness of the joint regime.**  The trivial response is lossless, satisfies the left
card's bare Kramers–Kronig relations and the left card's full causal analytic datum, and
vanishes on the real frequency axis; the right card is non-vacuous on its own terms.
This is the concrete non-empty witness required for a `proved` result. -/
theorem witness_joint_regime :
    losslessRegime zeroSusceptibility ∧
      KKR.BareKramersKronig zeroSusceptibility ∧
      KKR.CausalAnalyticData zeroSusceptibility ∧
      (∀ ω : ℝ, zeroSusceptibility.chi (ω : ℂ) = 0) ∧
      SHG.NontrivialityStatement :=
  ⟨zeroSusceptibility_lossless, zeroSusceptibility_bareKK,
    zeroSusceptibility_causalAnalyticData, fun _ => rfl, SHG.nontrivialityStatement⟩

/-- **Witness of the exclusion point.**  The excluded object really exists: a lossless
susceptibility with `χ'(0) = 1` is a legitimate `KKR.Susceptibility` and satisfies bridge B1,
but is refuted by the left card's Kramers–Kronig relations. -/
theorem witness_exclusion_point :
    losslessRegime constDispersionSusceptibility ∧
      constDispersionSusceptibility.chi_re 0 = 1 ∧
      ¬ KKR.BareKramersKronig constDispersionSusceptibility :=
  ⟨fun _ => rfl, rfl, not_bareKK_constDispersion⟩

/-- **Numeric witness of the right card on the joint regime.**  At phase matching the
right card's law gives `I₂ = η I₁² L²` (here `1 · 2² · 3² = 36`), while the medium carrying
it has vanishing linear dispersion at every frequency. -/
theorem witness_phase_matched_on_joint_regime (χ : KKR.Susceptibility)
    (h : losslessRegime χ) (hb : KKR.BareKramersKronig χ) :
    SHG.shgIntensity 1 2 3 0 = 36 ∧ ∀ ω : ℝ, χ.chi_re ω = 0 := by
  refine ⟨?_, fun ω => chi_re_eq_zero_of_lossless_bareKK χ h hb ω⟩
  norm_num [SHG.shgIntensity]

end ChemRelation
