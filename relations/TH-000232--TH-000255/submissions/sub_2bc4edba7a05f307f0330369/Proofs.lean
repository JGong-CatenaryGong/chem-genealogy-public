import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TH-000232 × TH-000255: bridge proofs and boundary observations

* `ChemRelation.singleton_meanRate`, `singleton_emission`,
  `singleton_curvatureInvariant`: the singleton right model induced by left
  parameters reproduces the left normalized population, total rate, lifetime,
  quantum yield, and zero curvature invariant.
* `ChemRelation.normalization_proved` (B1, convention) and
  `ChemRelation.homogeneousEmbedding_proved` (B2, discharged).
* `ChemRelation.reverseHomogeneous_proved` (B3, under the explicit hypothesis
  `0 < AIEHET.meanRate M`).
* `ChemRelation.curvatureInvariant_eq_zero_of_emission_eq_population`: the
  curvature invariant is exactly the obstruction to representing a right
  emission trace by a left single-state normalized population.
* `ChemRelation.not_heterogeneousCollapsesToSingle` (B4, excluded) and
  `ChemRelation.not_localRadiativeSplit` (B5, excluded).
-/

namespace ChemRelation

open scoped BigOperators

/-- The singleton right model has mean rate equal to the left total rate. -/
lemma singleton_meanRate {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    AIEHET.meanRate (singletonModel hkr hknr) = PHOTONQY.totalRate kr knr := by
  unfold AIEHET.meanRate singletonModel
  simp

/-- The singleton right emission equals the normalized left population. -/
lemma singleton_emission {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) (t : ℝ) :
    AIEHET.emission (singletonModel hkr hknr) t =
      PHOTONQY.population N0 kr knr t / N0 := by
  unfold AIEHET.emission singletonModel PHOTONQY.population
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  have harg : -(PHOTONQY.totalRate kr knr * t) =
      (-(PHOTONQY.totalRate kr knr)) * t := by ring
  rw [harg]
  field_simp [ne_of_gt hN0]

/-- The singleton right model has vanishing curvature invariant. -/
lemma singleton_curvatureInvariant {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    AIEHET.curvatureInvariant (singletonModel hkr hknr) = 0 := by
  apply (AIEHET.curvatureInvariant_eq_zero_iff_all_equal
    (singletonModel hkr hknr)).mpr
  intro i j
  cases i
  cases j
  rfl

/-- **Bridge premise B1 (convention).** Proved by explicit singleton
    construction on the normalized decay trace. -/
theorem normalization_proved : bridgePremise_normalization := by
  intro N0 kr knr hN0 hkr hknr
  refine ⟨singletonModel hkr hknr, ?_, ?_, ?_⟩
  · exact AIEHET.emission_zero (singletonModel hkr hknr)
  · intro t
    exact singleton_emission hN0 hkr hknr t
  · exact singleton_meanRate hkr hknr

/-- **Bridge premise B2 (discharged).** Homogeneous embedding: zero curvature
    invariant, reciprocal lifetime, and `Φ = kr / meanRate M`. -/
theorem homogeneousEmbedding_proved : bridgePremise_homogeneousEmbedding := by
  intro N0 kr knr hN0 hkr hknr
  refine ⟨singletonModel hkr hknr, singleton_curvatureInvariant hkr hknr, ?_, ?_⟩
  · rw [singleton_meanRate hkr hknr]
    rfl
  · rw [singleton_meanRate hkr hknr]
    simpa [PHOTONQY.totalRate] using PHOTONQY.quantumYield_eq_rateRatio hN0 hkr hknr

/-- **Bridge premise B3 (explicit hypothesis `0 < meanRate M`).** Any
    homogeneous right model with strictly positive mean rate is reproduced by a
    left single-state model with `kr = knr = meanRate M / 2 > 0`. -/
theorem reverseHomogeneous_proved : bridgePremise_reverseHomogeneous := by
  intro ι _ M hzero hpos
  have hall : ∀ i j : ι, M.rate i = M.rate j :=
    (AIEHET.curvatureInvariant_eq_zero_iff_all_equal M).mp hzero
  have hmean_eq : ∀ i : ι, M.rate i = AIEHET.meanRate M := by
    intro i
    unfold AIEHET.meanRate
    calc
      M.rate i = (∑ j : ι, M.w j) * M.rate i := by rw [M.w_sum, one_mul]
      _ = ∑ j : ι, M.w j * M.rate i := by rw [Finset.sum_mul]
      _ = ∑ j : ι, M.w j * M.rate j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hall j i]
  refine ⟨AIEHET.meanRate M / 2, AIEHET.meanRate M / 2, by linarith, by linarith, ?_, ?_⟩
  · unfold PHOTONQY.totalRate
    ring
  · intro t
    unfold AIEHET.emission PHOTONQY.population PHOTONQY.totalRate
    have hsum : (∑ i : ι, M.w i * Real.exp (-(M.rate i * t))) =
        ∑ i : ι, M.w i * Real.exp (-(AIEHET.meanRate M * t)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hmean_eq i]
    rw [hsum, ← Finset.sum_mul, M.w_sum, one_mul]
    have harg : (AIEHET.meanRate M / 2 + AIEHET.meanRate M / 2) =
        AIEHET.meanRate M := by ring
    rw [harg]
    have harg2 : -(AIEHET.meanRate M * t) = (-(AIEHET.meanRate M)) * t := by ring
    rw [harg2, one_mul]

/-- If a right emission trace coincides on all real `t` with a left
    single-state normalized population, then the right curvature invariant
    vanishes. This is the analytic obstruction linking the two model classes. -/
lemma curvatureInvariant_eq_zero_of_emission_eq_population
    {ι : Type*} [Fintype ι] (M : AIEHET.DecayModel ι)
    {N0 kr knr : ℝ} (hN0 : 0 < N0)
    (hfun : ∀ t : ℝ, AIEHET.emission M t =
      PHOTONQY.population N0 kr knr t / N0) :
    AIEHET.curvatureInvariant M = 0 := by
  let f : ℝ → ℝ := fun t => PHOTONQY.population N0 kr knr t / N0
  have heq : AIEHET.emission M = f := funext hfun
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-(kr + knr) * f t) t := by
    intro t
    have h := (PHOTONQY.population_hasDerivAt N0 kr knr t).div_const N0
    convert h using 1 <;> ring
  have hderiv_f : deriv f = fun t => -(kr + knr) * f t := by
    funext t
    exact (hf_deriv t).deriv
  have hf_deriv2 : HasDerivAt (fun t => -(kr + knr) * f t)
      ((-(kr + knr)) * (-(kr + knr) * f 0)) 0 := by
    exact (hf_deriv 0).const_mul (-(kr + knr))
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [PHOTONQY.population_zero]
    field_simp [ne_of_gt hN0]
  have hslope : AIEHET.initialSlope M = -(kr + knr) * f 0 := by
    unfold AIEHET.initialSlope
    rw [heq]
    exact (hf_deriv 0).deriv
  have hcurv : AIEHET.initialCurvature M =
      (-(kr + knr)) * (-(kr + knr) * f 0) := by
    unfold AIEHET.initialCurvature
    rw [heq, hderiv_f]
    exact hf_deriv2.deriv
  unfold AIEHET.curvatureInvariant
  rw [hcurv, hslope, AIEHET.emission_zero M, hf0]
  ring

/-- **Bridge premise B4 (excluded).** The right's heterogeneous witness has
    curvature invariant `1 > 0`, hence cannot be a left single-state
    normalized population. -/
theorem not_heterogeneousCollapsesToSingle :
    ¬ bridgePremise_heterogeneousCollapsesToSingle := by
  intro h
  rcases h AIEHET.witnessHeterogeneous AIEHET.witness_hetero_strict with
    ⟨N0, kr, knr, hN0, _hkr, _hknr, hfun⟩
  have hzero := curvatureInvariant_eq_zero_of_emission_eq_population
    AIEHET.witnessHeterogeneous hN0 hfun
  have hone := AIEHET.witness_hetero_curvature
  rw [hzero] at hone
  norm_num at hone

/-- **Bridge premise B5 (excluded).** The right's heterogeneous witness has a
    zero-rate environment (`rate 0 = 0`), which forbids a positive radiative
    channel plus a nonnegative nonradiative channel. -/
theorem not_localRadiativeSplit : ¬ bridgePremise_localRadiativeSplit := by
  intro h
  rcases h AIEHET.witnessHeterogeneous with ⟨kr, hkr_pos, hknr, _hsum⟩
  have h0 := hkr_pos (0 : Fin 2)
  have hle := hknr (0 : Fin 2)
  have hrate0 : AIEHET.witnessHeterogeneous.rate (0 : Fin 2) = 0 := by
    simp [AIEHET.witnessHeterogeneous]
  rw [hrate0] at hle
  linarith

end ChemRelation
