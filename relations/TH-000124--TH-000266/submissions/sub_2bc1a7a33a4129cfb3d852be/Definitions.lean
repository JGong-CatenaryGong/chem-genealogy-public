import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory
open scoped BigOperators

/-!
# TH-000124 × TH-000266: bridge definitions

Candidate space:

* left theory `TH-000124` (`CANON.*`): a finite nonempty discrete canonical
  ensemble `C : CANON.Ensemble ι` with energies `E_i = C.energy i`, inverse
  temperature `β = C.beta > 0`, partition sum `Z(β) = ∑_i exp(-(β * E_i))`,
  mean energy `U = ⟨E⟩`, energy variance `Var(E)`, and heat capacity
  `C_V = Var(E) / (k_B T²)` with `T = 1/(k_B β)`;
* right theory `TH-000266` (`NPT.*`): a Boltzmann-weighted ensemble on an
  arbitrary measure space (`NPT.nptZ`, `NPT.nptMeanH`, `NPT.nptVarH`,
  `NPT.nptLogZ`, `NPT.general_ensemble_response`) with microscopic enthalpy
  `𝓗 = E + p * V` and response identity `Var(𝓗) = ∂²_β ln Z ≥ 0`.

Bridge premises (all explicit, all relative to the candidate space):

* B1 `bridgePremise_betaConvention` (discharged, convention): the inverse
  temperature `CANON.betaOfTemperature kB T = 1/(k_B T)` coincides
  definitionally with `NPT.inverseTemperature kB T`.
* B2 `bridgePremise_discreteCountMeasure` (discharged): the finite discrete
  canonical ensemble is the `p = 0`, `V ≡ 0` instance of the general
  Boltzmann integral on the finite counting measure space
  (`Ω = ι`, `μ = Measure.count`, discrete measurable space `⊤`); under this
  map `NPT.nptZ = CANON.partitionAt`, `NPT.nptMeanH = CANON.meanEnergyAt`,
  `NPT.nptVarH = CANON.varianceAt`, `NPT.nptLogZ = log ∘ partitionAt`.
* B3 `bridgePremise_derivativeRegularity` (discharged): the differentiation
  under the integral sign required by `NPT.general_ensemble_response` is
  discharged on the discrete bridge by `CANON.Ensemble.hasDerivAt_partitionAt`
  and `CANON.Ensemble.hasDerivAt_weightedEnergyAt`.
* B4 `bridgePremise_pressureVolumeIndependence` (excluded): the claim that
  the NPT volume/pressure coupling (`𝓗 = E + pV`, `p ≠ 0`, volume variation)
  is invisible to the left fixed-volume canonical ensemble is refuted by an
  explicit finite distinguishing witness.

Relation: `resultEquivalence` on the bridge B1-B3, with an explicit
distinguishability boundary (B4) when the bridge is dropped.

Toolchain: leanprover/lean4:v4.36.0, mathlib v4.36.0, kernel-1.0.0.
-/

namespace ChemRelation

variable {ι : Type*} [Fintype ι]

/-! ## Bridge premises -/

/-- B1 (convention, discharged): the two inverse-temperature conventions
    `CANON.betaOfTemperature` and `NPT.inverseTemperature` are definitionally
    the same function `1/(k_B T)`. -/
def bridgePremise_betaConvention : Prop :=
  ∀ kB T : ℝ, CANON.betaOfTemperature kB T = NPT.inverseTemperature kB T

/-- B2 (discharged): on the discrete counting-measure bridge with pressure
    `p = 0` and volume observable `V ≡ 0`, the right general Boltzmann objects
    coincide with the left canonical partition sum, mean energy, variance, and
    log-partition function. -/
def bridgePremise_discreteCountMeasure : Prop :=
  ∀ {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (b : ℝ),
    letI : MeasurableSpace ι := ⊤
    (NPT.nptZ (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.partitionAt b) ∧
    (NPT.nptMeanH (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.meanEnergyAt b) ∧
    (NPT.nptVarH (Measure.count : Measure ι) C.energy (fun _ => 0) b 0 = C.varianceAt b) ∧
    (NPT.nptLogZ (Measure.count : Measure ι) C.energy (fun _ => 0) 0 b =
      Real.log (C.partitionAt b))

/-- B3 (discharged): differentiation under the integral sign on the discrete
    bridge, i.e. `∂_β nptZ = -nptM1` and `∂_β nptM1 = -nptM2`, holds globally
    by the left analytic derivative theorems. -/
def bridgePremise_derivativeRegularity : Prop :=
  ∀ {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (b : ℝ),
    letI : MeasurableSpace ι := ⊤
    (HasDerivAt (fun b' => NPT.nptZ (Measure.count : Measure ι) C.energy (fun _ => 0) b' 0)
      (-NPT.nptM1 (Measure.count : Measure ι) C.energy (fun _ => 0) b 0) b) ∧
    (HasDerivAt (fun b' => NPT.nptM1 (Measure.count : Measure ι) C.energy (fun _ => 0) b' 0)
      (-NPT.nptM2 (Measure.count : Measure ι) C.energy (fun _ => 0) b 0) b)

/-- B4 (candidate, excluded): the NPT partition integral with pressure `p = 1`
    and a non-constant volume observable `V : Bool → ℝ` equals the
    corresponding zero-pressure canonical partition sum `2`.  This candidate
    bridge is refuted in `Proofs.lean`. -/
def bridgePremise_pressureVolumeIndependence : Prop :=
  letI : MeasurableSpace Bool := ⊤
  NPT.nptZ (Measure.count : Measure Bool) (fun _ => 0)
    (fun b : Bool => if b then 1 else 0) 1 1 = 2

end ChemRelation
