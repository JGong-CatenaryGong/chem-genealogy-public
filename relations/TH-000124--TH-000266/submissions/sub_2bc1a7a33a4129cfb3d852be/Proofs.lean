import Definitions

open MeasureTheory
open scoped BigOperators

/-!
# TH-000124 × TH-000266: bridge proofs and boundary observations

* `ChemRelation.nptZ_eq_partitionAt` and companions: the discrete
  counting-measure bridge B2 identifies the right general Boltzmann objects
  with the left canonical partition sum, mean energy, variance, and log-Z.
* `ChemRelation.discrete_hasDerivAt_nptZ` / `discrete_hasDerivAt_nptM1`:
  bridge B3 is discharged by left analyticity.
* `ChemRelation.npt_response_specializes_to_canon`: running
  `NPT.general_ensemble_response` on the discrete bridge reproduces the left
  `U = -∂_β ln Z` identity.
* `ChemRelation.not_bridge_free_identification`: an explicit finite
  distinguishing witness refutes the unbridged pressure/volume coupling B4.
-/

namespace ChemRelation

variable {ι : Type*} [Fintype ι]

/-! ## Integrability on a finite counting measure -/
lemma integrable_count_fintype (f : ι → ℝ) :
    letI : MeasurableSpace ι := ⊤
    Integrable f (Measure.count : Measure ι) := by
  letI : MeasurableSpace ι := ⊤
  rw [integrable_count_iff]
  exact (hasSum_fintype (fun i : ι => ‖f i‖)).summable

/-! ## B2: discrete counting-measure bridge -/
lemma nptZ_eq_partitionAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptZ (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.partitionAt b := by
  letI : MeasurableSpace ι := ⊤
  simp [NPT.nptZ, NPT.nptWeight, NPT.microEnthalpy, CANON.Ensemble.partitionAt]

lemma nptM1_eq_weightedEnergyAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptM1 (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.weightedEnergyAt b := by
  letI : MeasurableSpace ι := ⊤
  simp [NPT.nptM1, NPT.nptWeight, NPT.microEnthalpy, CANON.Ensemble.weightedEnergyAt]

lemma nptM2_eq_weightedEnergySqAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptM2 (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.weightedEnergySqAt b := by
  letI : MeasurableSpace ι := ⊤
  simp [NPT.nptM2, NPT.nptWeight, NPT.microEnthalpy, CANON.Ensemble.weightedEnergySqAt]

lemma nptMeanH_eq_meanEnergyAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptMeanH (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.meanEnergyAt b := by
  letI : MeasurableSpace ι := ⊤
  rw [NPT.nptMeanH, nptM1_eq_weightedEnergyAt, nptZ_eq_partitionAt,
    C.meanEnergyAt_eq_weighted_div]

lemma nptSecondMomentH_eq_secondMomentAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptSecondMomentH (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 =
      C.secondMomentAt b := by
  letI : MeasurableSpace ι := ⊤
  rw [NPT.nptSecondMomentH, nptM2_eq_weightedEnergySqAt, nptZ_eq_partitionAt,
    C.secondMomentAt_eq_weighted_div]

lemma nptVarH_eq_varianceAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptVarH (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.varianceAt b := by
  letI : MeasurableSpace ι := ⊤
  rw [NPT.nptVarH, nptSecondMomentH_eq_secondMomentAt, nptMeanH_eq_meanEnergyAt,
    CANON.Ensemble.varianceAt]

lemma nptLogZ_eq_log_partitionAt (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptLogZ (Measure.count : Measure ι) C.energy (fun _ => 0) 0 b =
      Real.log (C.partitionAt b) := by
  letI : MeasurableSpace ι := ⊤
  simp [NPT.nptLogZ, nptZ_eq_partitionAt]

lemma nptLogZ_fun_eq_log_partitionAt (C : CANON.Ensemble ι) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptLogZ (Measure.count : Measure ι) C.energy (fun _ => 0) 0 =
      fun b => Real.log (C.partitionAt b) := by
  funext b
  exact nptLogZ_eq_log_partitionAt C b

/-! ## B3: differentiation under the integral sign, discharged by left analyticity -/
lemma discrete_hasDerivAt_nptZ (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    HasDerivAt (fun b' => NPT.nptZ (Measure.count : Measure ι) C.energy (fun _ => 0) b' 0)
      (-NPT.nptM1 (Measure.count : Measure ι) C.energy (fun _ => 0) b 0) b := by
  letI : MeasurableSpace ι := ⊤
  have h := C.hasDerivAt_partitionAt b
  convert h using 1
  · ext b'
    exact nptZ_eq_partitionAt C b'
  · rw [nptM1_eq_weightedEnergyAt]

lemma discrete_hasDerivAt_nptM1 (C : CANON.Ensemble ι) (b : ℝ) :
    letI : MeasurableSpace ι := ⊤
    HasDerivAt (fun b' => NPT.nptM1 (Measure.count : Measure ι) C.energy (fun _ => 0) b' 0)
      (-NPT.nptM2 (Measure.count : Measure ι) C.energy (fun _ => 0) b 0) b := by
  letI : MeasurableSpace ι := ⊤
  have h := C.hasDerivAt_weightedEnergyAt b
  convert h using 1
  · ext b'
    exact nptM1_eq_weightedEnergyAt C b'
  · rw [nptM2_eq_weightedEnergySqAt]

/-! ## Bridge premises discharged on the candidate space -/
lemma betaConvention_proved : bridgePremise_betaConvention := fun _ _ => rfl

lemma discreteCountMeasure_proved : bridgePremise_discreteCountMeasure := by
  intro ι _ C b
  letI : MeasurableSpace ι := ⊤
  exact ⟨nptZ_eq_partitionAt C b, nptMeanH_eq_meanEnergyAt C b,
    nptVarH_eq_varianceAt C b, nptLogZ_eq_log_partitionAt C b⟩

lemma derivativeRegularity_proved : bridgePremise_derivativeRegularity := by
  intro ι _ C b
  letI : MeasurableSpace ι := ⊤
  exact ⟨discrete_hasDerivAt_nptZ C b, discrete_hasDerivAt_nptM1 C b⟩

/-! ## Running the right general response on the discrete bridge -/
lemma npt_response_specializes_to_canon (C : CANON.Ensemble ι) :
    letI : MeasurableSpace ι := ⊤
    NPT.nptMeanH (Measure.count : Measure ι) C.energy (fun _ => 0) C.beta 0 =
      -deriv (NPT.nptLogZ (Measure.count : Measure ι) C.energy (fun _ => 0) 0) C.beta := by
  letI : MeasurableSpace ι := ⊤
  have h := (NPT.general_ensemble_response (μ := (Measure.count : Measure ι))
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
    (integrable_count_fintype _)).1
  rw [nptMeanH_eq_meanEnergyAt, nptLogZ_fun_eq_log_partitionAt] at h
  rw [nptMeanH_eq_meanEnergyAt, nptLogZ_fun_eq_log_partitionAt]
  exact h

/-! ## B4: explicit distinguishing witness outside the bridge -/
lemma not_bridge_free_identification :
    letI : MeasurableSpace Bool := ⊤
    NPT.nptZ (Measure.count : Measure Bool) (fun _ => 0)
      (fun b : Bool => if b then 1 else 0) 1 1 ≠ 2 := by
  letI : MeasurableSpace Bool := ⊤
  simp [NPT.nptZ, NPT.nptWeight, NPT.microEnthalpy]
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

lemma pressureVolumeIndependence_excluded :
    ¬ bridgePremise_pressureVolumeIndependence := by
  dsimp only [bridgePremise_pressureVolumeIndependence]
  exact not_bridge_free_identification

end ChemRelation
