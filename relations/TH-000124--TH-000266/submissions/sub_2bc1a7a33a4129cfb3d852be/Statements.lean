import Proofs

open MeasureTheory
open scoped BigOperators

/-!
# TH-000124 × TH-000266: main relation statement and witnesses

`ChemRelation.Result` bundles the `resultEquivalence` relation on the
explicit bridge B1-B3 together with the distinguishability boundary B4 and a
non-empty concrete witness:

* running `NPT.general_ensemble_response` (right, TH-000266) on the finite
  counting-measure bridge reproduces the left `CANON` response identities
  `U = -∂_β ln Z`, `Var(E) = ∂²_β ln Z`, and `Var(E) ≥ 0`;
* the three response quantities of the right general Boltzmann ensemble
  coincide with the left canonical ones (`resultEquivalence_*`);
* dropping the bridge, a finite two-point model with `p = 1` and non-constant
  volume observable separates the NPT partition integral from the canonical
  partition sum (`not_bridge_free_identification`), so the two theories are
  not unconditionally equivalent;
* the two-level canonical ensemble `E = (0, 1)`, `β = log 2` provides a
  concrete non-vacuous numerical witness (`bridge_witness_twoLevel`):
  mean `1/3` and variance `2/9` on both sides of the bridge.
-/

namespace ChemRelation

variable {ι : Type*} [Fintype ι]

/-! ## The right general response, instantiated on the discrete bridge -/
lemma discreteNPTResponse_proved (C : CANON.Ensemble ι) :
    letI : MeasurableSpace ι := ⊤
    (C.meanEnergyAt C.beta = -deriv (fun b => Real.log (C.partitionAt b)) C.beta) ∧
    (C.varianceAt C.beta = deriv (deriv (fun b => Real.log (C.partitionAt b))) C.beta) ∧
    (0 ≤ C.varianceAt C.beta) := by
  letI : MeasurableSpace ι := ⊤
  have h := NPT.general_ensemble_response (μ := (Measure.count : Measure ι))
    (E := C.energy) (V := fun _ => 0)
    (β := C.beta) (p := 0) (s := Set.univ)
    (by simp)
    isOpen_univ
    (by
      intro b _
      simpa [nptZ_eq_partitionAt] using C.partitionAt_pos b)
    (by
      intro b _
      simpa using discrete_hasDerivAt_nptZ C b)
    (by
      simpa using discrete_hasDerivAt_nptM1 C C.beta)
    (integrable_count_fintype _)
    (integrable_count_fintype _)
    (integrable_count_fintype _)
  rcases h with ⟨h1, h2, h3⟩
  rw [nptMeanH_eq_meanEnergyAt, nptLogZ_fun_eq_log_partitionAt] at h1
  rw [nptVarH_eq_varianceAt, nptLogZ_fun_eq_log_partitionAt] at h2
  rw [nptVarH_eq_varianceAt] at h3
  refine ⟨h1, h2, h3⟩

/-! ## Result equivalence (three response quantities) -/
lemma resultEquivalence_mean (C : CANON.Ensemble ι) :
    letI : MeasurableSpace ι := ⊤
    (NPT.nptMeanH (Measure.count : Measure ι) C.energy (fun _ => 0) C.beta 0 =
      -deriv (NPT.nptLogZ (Measure.count : Measure ι) C.energy (fun _ => 0) 0) C.beta) ↔
    (deriv (fun b => Real.log (C.partitionAt b)) C.beta = -(C.meanEnergyAt C.beta)) := by
  rw [nptMeanH_eq_meanEnergyAt, nptLogZ_fun_eq_log_partitionAt]
  constructor <;> intro h <;> linarith

lemma resultEquivalence_variance (C : CANON.Ensemble ι) :
    letI : MeasurableSpace ι := ⊤
    (NPT.nptVarH (Measure.count : Measure ι) C.energy (fun _ => 0) C.beta 0 =
      deriv (deriv (NPT.nptLogZ (Measure.count : Measure ι) C.energy (fun _ => 0) 0)) C.beta) ↔
    (C.varianceAt C.beta =
      deriv (deriv (fun b => Real.log (C.partitionAt b))) C.beta) := by
  rw [nptVarH_eq_varianceAt, nptLogZ_fun_eq_log_partitionAt]

lemma resultEquivalence_nonneg (C : CANON.Ensemble ι) :
    letI : MeasurableSpace ι := ⊤
    (0 ≤ NPT.nptVarH (Measure.count : Measure ι) C.energy (fun _ => 0) C.beta 0) ↔
      (0 ≤ C.varianceAt C.beta) := by
  rw [nptVarH_eq_varianceAt]

/-! ## The response-equivalence bundle as a Prop -/
def bridgeResponseEquivalence (C : CANON.Ensemble ι) : Prop :=
  letI : MeasurableSpace ι := ⊤
  (NPT.nptMeanH (Measure.count : Measure ι) C.energy (fun _ => 0) C.beta 0 =
    C.meanEnergyAt C.beta) ∧
  (NPT.nptVarH (Measure.count : Measure ι) C.energy (fun _ => 0) C.beta 0 =
    C.varianceAt C.beta) ∧
  (C.meanEnergyAt C.beta = -deriv (fun b => Real.log (C.partitionAt b)) C.beta) ∧
  (C.varianceAt C.beta =
    deriv (deriv (fun b => Real.log (C.partitionAt b))) C.beta) ∧
  (0 ≤ C.varianceAt C.beta) ∧
  (0 ≤ C.heatCapacityAt 1 C.beta)

lemma bridgeResponseEquivalence_proved (C : CANON.Ensemble ι) :
    bridgeResponseEquivalence C := by
  dsimp only [bridgeResponseEquivalence]
  letI : MeasurableSpace ι := ⊤
  rcases discreteNPTResponse_proved C with ⟨hm, hv, hnonneg⟩
  exact ⟨nptMeanH_eq_meanEnergyAt C C.beta, nptVarH_eq_varianceAt C C.beta,
    hm, hv, hnonneg, CANON.heatCapacity_nonneg C 1 zero_lt_one⟩

/-! ## Non-empty concrete witness at the left two-level system -/
noncomputable def twoLevelWitness : CANON.Ensemble Bool :=
  CANON.Examples.twoLevel (Real.log 2) (Real.log_pos (by norm_num))

def bridgeWitnessTwoLevel : Prop :=
  letI : MeasurableSpace Bool := ⊤
  NPT.nptMeanH (Measure.count : Measure Bool) twoLevelWitness.energy
    (fun _ => 0) (Real.log 2) 0 = 1 / 3 ∧
  NPT.nptVarH (Measure.count : Measure Bool) twoLevelWitness.energy
    (fun _ => 0) (Real.log 2) 0 = 2 / 9

lemma bridge_witness_twoLevel : bridgeWitnessTwoLevel := by
  dsimp only [bridgeWitnessTwoLevel]
  constructor
  · rw [nptMeanH_eq_meanEnergyAt]
    exact CANON.Examples.twoLevel_mean
  · rw [nptVarH_eq_varianceAt]
    exact CANON.Examples.twoLevel_variance

/-! ## Main relation declaration -/
theorem Result :
    bridgePremise_betaConvention ∧
    bridgePremise_discreteCountMeasure ∧
    bridgePremise_derivativeRegularity ∧
    ¬ bridgePremise_pressureVolumeIndependence ∧
    (∀ {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι), bridgeResponseEquivalence C) ∧
    bridgeWitnessTwoLevel := by
  refine ⟨betaConvention_proved, discreteCountMeasure_proved,
    derivativeRegularity_proved, pressureVolumeIndependence_excluded, ?_,
    bridge_witness_twoLevel⟩
  intro ι _ C
  exact bridgeResponseEquivalence_proved C

end ChemRelation
