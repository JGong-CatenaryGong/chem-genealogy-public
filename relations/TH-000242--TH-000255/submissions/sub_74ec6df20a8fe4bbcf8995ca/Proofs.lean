import Statements
import Mathlib.Tactic.FieldSimp

/-!
# ChemRelation — proofs

The normal-state embedding rewrites the one-point AIEHET sum over `Unit`; the
zero-curvature statements use the right `curvature_zero_iff` and
`curvature_strict_iff`; the tautomer non-embedding compares values at `t=0`
using `ESIPT.tautomerPop_zero` and `AIEHET.initial_emission_normalization`.
-/

noncomputable section

namespace ChemRelation

open ESIPT AIEHET

/-- Normal-state survival equals the homogeneous AIEHET trace. -/
theorem normalEmbedding : normalEmbeddingStatement := by
  intro p N0 hN0 t
  unfold AIEHET.emission normalModel ESIPT.normalPop
  simp
  field_simp [hN0]

/-- The normal-state homogeneous trace has curvature invariant zero and is not
strictly heterogeneous. -/
theorem normalCurvatureZero : normalCurvatureZeroStatement := by
  intro p
  constructor
  · have hR : ∀ i j : Unit, (normalModel p).rate i = (normalModel p).rate j := by
      intro i j
      rfl
    have h := (AIEHET.curvature_zero_iff (normalModel p)).mpr hR
    simpa [AIEHET.curvatureInvariant] using h
  · intro hpos
    have h := (AIEHET.curvature_strict_iff (normalModel p)).mp
      (by simpa [AIEHET.curvatureInvariant] using hpos)
    obtain ⟨i, j, hij⟩ := h
    exact hij rfl

/-- The normalized tautomer trace vanishes at `t = 0`. -/
theorem tautomerNormalizationZero : tautomerNormalizationZeroStatement := by
  intro p N0 k_r _ _
  simp [normalizedTautomerEmission, ESIPT.tautomerPop_zero]

/-- The normalized tautomer trace is a signed difference of two exponentials. -/
theorem tautomerSignedExpansion : tautomerSignedExpansionStatement := by
  intro p N0 k_r _ _ _ t
  unfold normalizedTautomerEmission ESIPT.tautomerPop
  ring

/-- The normalized tautomer trace cannot equal any normalized AIEHET emission. -/
theorem tautomerNoPositiveMixture : tautomerNoPositiveMixtureStatement := by
  intro p N0 k_r _ _ ι _ M heq
  have hF0 : normalizedTautomerEmission p N0 k_r 0 = 0 :=
    tautomerNormalizationZero p N0 k_r (by assumption) (by assumption)
  have hM0 : AIEHET.emission M 0 = 1 := AIEHET.initial_emission_normalization M
  have h0 := congrFun heq 0
  rw [hF0, hM0] at h0
  norm_num at h0

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨normalEmbedding, normalCurvatureZero, tautomerNormalizationZero,
    tautomerSignedExpansion, tautomerNoPositiveMixture⟩

/-- Concrete witness with the ESIPT principal rate record and `k_r = 1/2`. -/
theorem witness : witnessStatement := by
  have hE : AIEHET.emission (normalModel ESIPT.witnessParams) 0 = 1 :=
    AIEHET.initial_emission_normalization (normalModel ESIPT.witnessParams)
  have hCurv : AIEHET.curvatureInvariant (normalModel ESIPT.witnessParams) = 0 :=
    (normalCurvatureZero ESIPT.witnessParams).1
  have hNot : ¬ 0 < AIEHET.curvatureInvariant (normalModel ESIPT.witnessParams) :=
    (normalCurvatureZero ESIPT.witnessParams).2
  have hCount : ESIPT.photonCount ESIPT.witnessParams 1 (1 / 2) = 1 / 4 :=
    ESIPT.witness_photonCount
  have hF0 : normalizedTautomerEmission ESIPT.witnessParams 1 (1 / 2) 0 = 0 :=
    tautomerNormalizationZero ESIPT.witnessParams 1 (1 / 2) (by norm_num) (by norm_num)
  have hNe : normalizedTautomerEmission ESIPT.witnessParams 1 (1 / 2) ≠
      AIEHET.emission (normalModel ESIPT.witnessParams) :=
    tautomerNoPositiveMixture ESIPT.witnessParams 1 (1 / 2)
      (by norm_num) (by norm_num) (normalModel ESIPT.witnessParams)
  exact ⟨hE, hCurv, hNot, hCount, hF0, hNe⟩

end ChemRelation
