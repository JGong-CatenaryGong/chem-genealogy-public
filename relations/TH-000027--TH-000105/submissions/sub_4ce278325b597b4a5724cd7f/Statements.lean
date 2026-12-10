/-
  ChemRelation — statements and primary result for the relation between
  TH-000027 FluorPhos (fluorescence/phosphorescence kinetic branching) and
  TH-000105 FANO (single-resonance discrete-continuum interference lineshape).

  The relation proved here is a mathematical coincidence, not a physical model
  equivalence: for every `(D, q, ε)`, the Fano profile equals `D²` times the
  left phosphorescence/fluorescence yield ratio of the decoded two-state scheme
  `fanoRates q ε`.  The boundary theorems show that the Fano profile is not a
  quantum yield, and that the decoding is not unique.
-/
import Proofs

namespace ChemRelation

open FluorPhos

/-- Primary relation statement: for every real scale `D`, asymmetry `q` and
reduced energy `ε`, the Fano profile equals `D²` times the left
phosphorescence/fluorescence yield ratio of the decoded level scheme. -/
def ResultStatement : Prop :=
  ∀ D q ε : ℝ, FANO.profile D q ε = D ^ 2 * (fanoRates q ε).yieldRatio

/-- **Primary result**: the exact algebraic coincidence between the Fano profile
and the left yield ratio. -/
theorem Result : ResultStatement :=
  profile_eq_yieldRatio

/-- Concrete nonempty witness: at `D=1, q=2, ε=1/2` both sides equal `5`. -/
theorem witness_value :
    FANO.profile 1 2 (1 / 2) = 5 ∧ (fanoRates 2 (1 / 2)).yieldRatio = 5 :=
  ⟨fano_2_half, fanoRates_2_half_yieldRatio⟩

/-- The decoded scheme in the witness is a genuine level scheme with
`Φ_F = 4/29`, so the witness is not vacuous. -/
theorem witness_yield :
    (fanoRates 2 (1 / 2)).fluorescenceYield = 4 / 29 :=
  fanoRates_2_half_fluorescenceYield

/-- **Compatibility boundary**: the Fano profile can exceed one while every
left quantum yield is at most one.  Hence the coincidence is with the yield
*ratio*, not with `Φ_F` or `Φ_P`. -/
theorem fano_profile_not_a_yield :
    (1 : ℝ) < FANO.profile 1 2 0 ∧
      (∀ L : FluorPhos.LevelScheme,
        L.fluorescenceYield ≤ 1 ∧ L.phosphorescenceYield ≤ 1) ∧
      (¬ ∃ L : FluorPhos.LevelScheme,
        L.fluorescenceYield = FANO.profile 1 2 0) ∧
      (¬ ∃ L : FluorPhos.LevelScheme,
        L.phosphorescenceYield = FANO.profile 1 2 0) := by
  refine ⟨fano_peak_exceeds_one, ?_, no_fluorescence_realization,
    no_phosphorescence_realization⟩
  intro L
  exact ⟨L.fluorescenceYield_le_one, phosphorescenceYield_le_one L⟩

/-- **Non-uniqueness boundary**: the same Fano value `5` is decoded by two left
level schemes with different fluorescence yields, so the algebraic bridge is
not invertible and does not establish a model equivalence. -/
theorem decoding_not_unique :
    FANO.profile 1 2 (1 / 2) = (fanoRates 2 (1 / 2)).yieldRatio ∧
      FANO.profile 1 2 (1 / 2) = altScheme.yieldRatio ∧
      altScheme.fluorescenceYield ≠ (fanoRates 2 (1 / 2)).fluorescenceYield := by
  refine ⟨fano_2_half.trans fanoRates_2_half_yieldRatio.symm, ?_, ?_⟩
  · rw [fano_2_half, altScheme_yieldRatio]
  · rw [altScheme_fluorescenceYield, fanoRates_2_half_fluorescenceYield]
    norm_num

end ChemRelation
