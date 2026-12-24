import Definitions
import Proofs

/-!
# TH-000232 × TH-000255: main relation statement and witnesses

`ChemRelation.Result` bundles the regime-limit relation between the two
accepted interfaces:

* the left single-state photon-counting quantum yield theory (`PHOTONQY.*`)
  embeds exactly as the homogeneous (zero-variance) degenerate case of the
  right finite heterogeneous local-decay theory (`AIEHET.*`), with the
  singleton model `singletonModel`, `meanRate = totalRate`, reciprocal lifetime,
  `Φ = kr / meanRate`, and vanishing curvature invariant;
* conversely every right model with vanishing curvature invariant and strictly
  positive mean rate is reproduced by a left single-state model;
* strictly positive curvature invariant is a distinguishing criterion: the
  right's `witnessHeterogeneous` (curvature invariant `1`) cannot be reproduced
  by any left single-state normalized population, and the candidate universal
  radiative/nonradiative split of local rates is excluded.
-/

namespace ChemRelation

open scoped BigOperators

/-- The singleton right model induced by the left numerical witness
    `kr = 3, knr = 5` (total rate `8`). -/
def numericSingletonModel : AIEHET.DecayModel Unit :=
  singletonModel (kr := 3) (knr := 5) (by norm_num) (by norm_num)

/-- Concrete bridge witness on the left's numerical parameters `N0=2, kr=3,
knr=5`: the induced right singleton model has mean rate `8`, curvature
invariant `0`, lifetime `1/8`, quantum yield `3/8 = 3 / 8`, and normalized
emission identical to the left population trajectory. -/
theorem left_right_numeric_witness :
    AIEHET.meanRate numericSingletonModel = 8 ∧
    AIEHET.curvatureInvariant numericSingletonModel = 0 ∧
    PHOTONQY.lifetime 3 5 = (AIEHET.meanRate numericSingletonModel)⁻¹ ∧
      PHOTONQY.quantumYield 2 3 5 = 3 / AIEHET.meanRate numericSingletonModel ∧
    (∀ t : ℝ, AIEHET.emission numericSingletonModel t =
      PHOTONQY.population 2 3 5 t / 2) := by
  unfold numericSingletonModel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [singleton_meanRate (by norm_num) (by norm_num)]
    norm_num [PHOTONQY.totalRate]
  · exact singleton_curvatureInvariant (by norm_num) (by norm_num)
  · rw [singleton_meanRate (by norm_num) (by norm_num)]
    norm_num [PHOTONQY.lifetime, PHOTONQY.totalRate]
  · rw [singleton_meanRate (by norm_num) (by norm_num)]
    simpa [PHOTONQY.totalRate] using PHOTONQY.quantumYield_eq_rateRatio
      (N0 := 2) (kr := 3) (knr := 5) (by norm_num) (by norm_num) (by norm_num)
  · intro t
    exact singleton_emission (N0 := 2) (kr := 3) (knr := 5)
      (by norm_num) (by norm_num) (by norm_num) t

/-- Concrete distinguishing witness on the right:
    `AIEHET.witnessHeterogeneous` has curvature invariant `1 > 0`, hence by
    `curvatureInvariant_eq_zero_of_emission_eq_population` its emission trace
    cannot coincide with any left single-state normalized population. -/
theorem right_hetero_distinguishing_witness :
    0 < AIEHET.curvatureInvariant AIEHET.witnessHeterogeneous ∧
    ∀ (N0 kr knr : ℝ), 0 < N0 → 0 < kr → 0 ≤ knr →
      ¬ (∀ t : ℝ, AIEHET.emission AIEHET.witnessHeterogeneous t =
          PHOTONQY.population N0 kr knr t / N0) := by
  constructor
  · exact AIEHET.witness_hetero_strict
  · intro N0 kr knr hN0 _hkr _hknr hfun
    have hzero := curvatureInvariant_eq_zero_of_emission_eq_population
      AIEHET.witnessHeterogeneous hN0 hfun
    have hone := AIEHET.witness_hetero_curvature
    rw [hzero] at hone
    norm_num at hone

/-- Consequence of the left accepted main theorem `PHOTONQY.quantumYield_from_population`
    for the concrete numerical witness `N0=2, kr=3, knr=5`. -/
theorem left_main_numeric :
    PHOTONQY.quantumYield 2 3 5 = 3 / 8 ∧
    PHOTONQY.lifetime 3 5 = 1 / 8 ∧
    PHOTONQY.photonCount 2 3 5 = 3 / 4 := by
  obtain ⟨_, _, _, hlife, hphot, hqy, _, _, _⟩ :=
    PHOTONQY.quantumYield_from_population (N0 := 2) (kr := 3) (knr := 5)
      (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlife hphot hqy
  exact ⟨hqy, hlife, hphot⟩

/-- Consequence of the right accepted main theorem `AIEHET.aiehet_main`
    for the heterogeneous witness `AIEHET.witnessHeterogeneous`. -/
theorem right_main_hetero :
    AIEHET.emission AIEHET.witnessHeterogeneous 0 = 1 ∧
    AIEHET.weightedVariance AIEHET.witnessHeterogeneous = 1 ∧
    (0 < AIEHET.curvatureInvariant AIEHET.witnessHeterogeneous ↔
      ∃ i j : Fin 2, AIEHET.witnessHeterogeneous.rate i ≠
        AIEHET.witnessHeterogeneous.rate j) := by
  obtain ⟨h0, _, _, _, _, _, _, _, _, hstrict⟩ :=
    AIEHET.aiehet_main AIEHET.witnessHeterogeneous
  exact ⟨h0, AIEHET.witness_hetero_variance, hstrict⟩

/-- **Main relation declaration (`ChemRelation.Result`).**

Bundles the discharged bridge premises B1/B2, the reverse homogeneous
embedding B3 under its explicit `0 < meanRate M` hypothesis, the excluded
candidates B4/B5, concrete non-vacuity witnesses from both sides, the numeric
bridge instance, the distinguishing curvature witness, and both accepted
theories' primary theorems. -/
theorem Result :
    bridgePremise_normalization ∧
    bridgePremise_homogeneousEmbedding ∧
    bridgePremise_reverseHomogeneous ∧
    ¬ bridgePremise_heterogeneousCollapsesToSingle ∧
    ¬ bridgePremise_localRadiativeSplit ∧
    (AIEHET.meanRate numericSingletonModel = 8 ∧
      AIEHET.curvatureInvariant numericSingletonModel = 0 ∧
      PHOTONQY.lifetime 3 5 = (AIEHET.meanRate numericSingletonModel)⁻¹ ∧
      PHOTONQY.quantumYield 2 3 5 = 3 / AIEHET.meanRate numericSingletonModel ∧
      (∀ t : ℝ, AIEHET.emission numericSingletonModel t =
        PHOTONQY.population 2 3 5 t / 2)) ∧
    (0 < AIEHET.curvatureInvariant AIEHET.witnessHeterogeneous ∧
      ∀ (N0 kr knr : ℝ), 0 < N0 → 0 < kr → 0 ≤ knr →
        ¬ (∀ t : ℝ, AIEHET.emission AIEHET.witnessHeterogeneous t =
            PHOTONQY.population N0 kr knr t / N0)) ∧
    (PHOTONQY.quantumYield 2 3 5 = 3 / 8 ∧
      PHOTONQY.lifetime 3 5 = 1 / 8 ∧
      PHOTONQY.photonCount 2 3 5 = 3 / 4) ∧
    (AIEHET.emission AIEHET.witnessHeterogeneous 0 = 1 ∧
      AIEHET.weightedVariance AIEHET.witnessHeterogeneous = 1 ∧
      (0 < AIEHET.curvatureInvariant AIEHET.witnessHeterogeneous ↔
        ∃ i j : Fin 2, AIEHET.witnessHeterogeneous.rate i ≠
          AIEHET.witnessHeterogeneous.rate j)) := by
  refine ⟨normalization_proved, homogeneousEmbedding_proved,
    reverseHomogeneous_proved, not_heterogeneousCollapsesToSingle,
    not_localRadiativeSplit, left_right_numeric_witness,
    right_hetero_distinguishing_witness, left_main_numeric,
    right_main_hetero⟩

end ChemRelation
