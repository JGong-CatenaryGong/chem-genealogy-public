/-
  ChemRelation — proofs for the Fano / fluorescence-phosphorescence relation.

  The exact link is algebraic.  For the decoded level scheme `fanoRates q ε`,
  the left yield ratio is `(q+ε)²/(1+ε²)`, so the continuum-normalized Fano
  profile is `D²` times that ratio.  We also prove the boundary facts showing
  that this is a coincidence of the ratio, not of a quantum yield: every left
  yield is at most one, while the Fano profile reaches four at `D=1, q=2, ε=0`.
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChemRelation

open FluorPhos

/-- The left yield ratio of the decoded scheme is exactly the normalized Fano
shape `(q+ε)²/(1+ε²)`. -/
lemma fanoRates_yieldRatio (q ε : ℝ) :
    (fanoRates q ε).yieldRatio = (q + ε) ^ 2 / (1 + ε ^ 2) := by
  rw [FluorPhos.LevelScheme.yieldRatio_eq]
  simp [fanoRates]
  field_simp

/-- Main algebraic identity: for every real `D`, `q`, `ε`, the Fano profile is
`D²` times the left phosphorescence/fluorescence yield ratio of the decoded
two-state scheme. -/
lemma profile_eq_yieldRatio (D q ε : ℝ) :
    FANO.profile D q ε = D ^ 2 * (fanoRates q ε).yieldRatio := by
  rw [FluorPhos.LevelScheme.yieldRatio_eq]
  simp [fanoRates, FANO.profile]
  field_simp

/-- The phosphorescence yield of every left level scheme is at most one. -/
lemma phosphorescenceYield_le_one (L : FluorPhos.LevelScheme) :
    L.phosphorescenceYield ≤ 1 := by
  have h1 : L.phosphorescenceYield ≤ L.intersystemCrossingYield :=
    L.phosphorescenceYield_le_intersystemCrossingYield
  have h2 : L.intersystemCrossingYield ≤ 1 := by
    unfold FluorPhos.LevelScheme.intersystemCrossingYield FluorPhos.branchingRatio
    rw [div_le_one (by simpa [FluorPhos.LevelScheme.s1Total] using L.s1Total_pos)]
    have hk : L.kISC ≤ L.s1Total := by
      unfold FluorPhos.LevelScheme.s1Total
      linarith [L.kF_nonneg, L.kIC_nonneg]
    simpa [FluorPhos.LevelScheme.s1Total] using hk
  linarith

/-- The Fano peak used as the boundary witness has value `4`. -/
lemma fano_peak_value : FANO.profile 1 2 0 = 4 := by
  norm_num [FANO.profile]

/-- The same Fano peak is strictly larger than one. -/
lemma fano_peak_exceeds_one : (1 : ℝ) < FANO.profile 1 2 0 := by
  rw [fano_peak_value]
  norm_num

/-- No left fluorescence yield can equal the Fano peak at `D=1, q=2, ε=0`. -/
lemma no_fluorescence_realization :
    ¬ ∃ L : FluorPhos.LevelScheme, L.fluorescenceYield = FANO.profile 1 2 0 := by
  rintro ⟨L, h⟩
  have hle : L.fluorescenceYield ≤ 1 := L.fluorescenceYield_le_one
  have h4 : FANO.profile 1 2 0 = 4 := fano_peak_value
  linarith

/-- No left phosphorescence yield can equal the Fano peak at `D=1, q=2, ε=0`. -/
lemma no_phosphorescence_realization :
    ¬ ∃ L : FluorPhos.LevelScheme, L.phosphorescenceYield = FANO.profile 1 2 0 := by
  rintro ⟨L, h⟩
  have hle : L.phosphorescenceYield ≤ 1 := phosphorescenceYield_le_one L
  have h4 : FANO.profile 1 2 0 = 4 := fano_peak_value
  linarith

/-- An alternative left level scheme with the same yield ratio `5` as
`fanoRates 2 (1/2)` but a different fluorescence yield.  It shows that the
inverse decoding of a Fano value into a level scheme is not unique. -/
noncomputable def altScheme : FluorPhos.LevelScheme where
  kF := 1
  kISC := 5
  kIC := 0
  kP := 1
  kNR := 0
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- The alternative scheme has yield ratio `5`. -/
lemma altScheme_yieldRatio : altScheme.yieldRatio = 5 := by
  rw [FluorPhos.LevelScheme.yieldRatio_eq]
  simp [altScheme]

/-- The alternative scheme has fluorescence yield `1/6`. -/
lemma altScheme_fluorescenceYield : altScheme.fluorescenceYield = 1 / 6 := by
  norm_num [altScheme, FluorPhos.LevelScheme.fluorescenceYield,
    FluorPhos.LevelScheme.s1Total, FluorPhos.branchingRatio]

/-- The decoded scheme at `q=2, ε=1/2` has yield ratio `5`. -/
lemma fanoRates_2_half_yieldRatio : (fanoRates 2 (1 / 2)).yieldRatio = 5 := by
  rw [FluorPhos.LevelScheme.yieldRatio_eq]
  norm_num [fanoRates]

/-- The decoded scheme at `q=2, ε=1/2` has fluorescence yield `4/29`. -/
lemma fanoRates_2_half_fluorescenceYield :
    (fanoRates 2 (1 / 2)).fluorescenceYield = 4 / 29 := by
  norm_num [fanoRates, FluorPhos.LevelScheme.fluorescenceYield,
    FluorPhos.LevelScheme.s1Total, FluorPhos.branchingRatio]

/-- The Fano profile at `D=1, q=2, ε=1/2` has value `5`. -/
lemma fano_2_half : FANO.profile 1 2 (1 / 2) = 5 := by
  norm_num [FANO.profile]

/-- Every left yield ratio is realized by some Fano profile (with `D=1`). -/
lemma fano_realizes_yieldRatio (L : FluorPhos.LevelScheme) :
    ∃ q ε : ℝ, FANO.profile 1 q ε = L.yieldRatio := by
  refine ⟨Real.sqrt L.yieldRatio, 0, ?_⟩
  rw [profile_eq_yieldRatio, fanoRates_yieldRatio]
  simp [Real.sq_sqrt L.yieldRatio_nonneg]

/-- The ranges of the left yield ratio and the normalized Fano profile coincide
exactly: a real number is a left yield ratio iff it is a Fano profile value at
`D=1` for some `(q, ε)`. -/
theorem range_coincidence (r : ℝ) :
    (∃ L : FluorPhos.LevelScheme, L.yieldRatio = r) ↔
    (∃ q ε : ℝ, FANO.profile 1 q ε = r) := by
  constructor
  · rintro ⟨L, rfl⟩
    exact fano_realizes_yieldRatio L
  · rintro ⟨q, ε, h⟩
    refine ⟨fanoRates q ε, ?_⟩
    rw [← h, profile_eq_yieldRatio]
    ring

end ChemRelation
