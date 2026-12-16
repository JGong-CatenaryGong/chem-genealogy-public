/-
  Definitions for TH-000231 (AIEOBS): Measurement-Corrected Operational
  Definition of Aggregation-Induced Emission.

  Multiplicative measurement model for the two acquisition states `ref` and
  `agg`:
    B_s > 0        absorbed excitation photons during a matched acquisition,
    Phi_s ∈ (0,1)  emitted photons per absorbed photon (corrected quantum yield),
    g_s > 0        joint transmission, collection and detection factor,
    I_s = g_s B_s Phi_s  observed detector signal.

  Scattering, inner-filter, reabsorption and geometry effects enter only
  through the positive multiplicative factor `g_s`; they are recorded as
  explicit channel factors in `jointFactor`.
-/
import ChemLean.Kernel.Units

noncomputable section

namespace AIEOBS

/-- Acquisition state: reference state `ref` and aggregated state `agg`. -/
inductive State where
  | ref
  | agg
  deriving DecidableEq, Repr

/-- Joint transmission, collection and detection factor written as an explicit
    product of positive channel factors. The named slots for scattering,
    inner-filter, reabsorption and geometry record that these effects enter the
    measurement model only through `g_s` as an explicit multiplicative
    idealization. -/
noncomputable def jointFactor (transmission collection detection scattering
    innerFilter reabsorption geometry : ℝ) : ℝ :=
  transmission * collection * detection * scattering * innerFilter * reabsorption *
    geometry

/-- Data of the measurement model for matched acquisitions of the two states.
    `B s > 0` is the number of absorbed excitation photons, `Phi s ∈ (0,1)` is
    the corrected photoluminescence quantum yield (emitted photons per absorbed
    photon), and `g s > 0` is the joint transmission, collection and detection
    factor. -/
structure MeasurementModel where
  B : State → ℝ
  Phi : State → ℝ
  g : State → ℝ
  B_pos : ∀ s, 0 < B s
  Phi_pos : ∀ s, 0 < Phi s
  Phi_lt_one : ∀ s, Phi s < 1
  g_pos : ∀ s, 0 < g s

/-- Combined gain product `G_s = g_s B_s`, combining absorbed excitation
    photons with transmission, collection and detection. -/
noncomputable def gain (M : MeasurementModel) (s : State) : ℝ :=
  M.g s * M.B s

/-- Observed detector signal `I_s = g_s B_s Phi_s`. -/
noncomputable def observedSignal (M : MeasurementModel) (s : State) : ℝ :=
  M.g s * M.B s * M.Phi s

/-- Observed signal ratio `I_agg / I_ref`. -/
noncomputable def signalRatio (M : MeasurementModel) : ℝ :=
  observedSignal M State.agg / observedSignal M State.ref

/-- Calibration condition `g_agg B_agg = g_ref B_ref`, i.e.
    `G_agg = G_ref`. -/
def Calibrated (M : MeasurementModel) : Prop :=
  gain M State.agg = gain M State.ref

/-- Intrinsic AIE enhancement in the corrected quantum-yield model:
    `Phi_agg > Phi_ref`. -/
def IntrinsicAIE (M : MeasurementModel) : Prop :=
  M.Phi State.ref < M.Phi State.agg

/-- Raw observed enhancement: `I_agg > I_ref`. -/
def ObservedEnhancement (M : MeasurementModel) : Prop :=
  observedSignal M State.ref < observedSignal M State.agg

/-- Observation labels AIE, AIEE and ACQ are explicit tags in this measurement
    model; no chemical mechanism is attached to them. -/
inductive ObservationLabel where
  | AIE
  | AIEE
  | ACQ
  deriving DecidableEq, Repr

namespace ObservationLabel

/-- String tag associated with each observation label. -/
def tag : ObservationLabel → String
  | AIE => "AIE"
  | AIEE => "AIEE"
  | ACQ => "ACQ"

end ObservationLabel

/-- Unit and reference-state convention for the measurement model, reusing the
    kernel `ChemLean.Kernel.Units.QuantityConvention`. -/
def aieobsConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "B_s, Φ_s, g_s, I_s"
  unit := "B_s is an absorbed-photon count per matched acquisition; Φ_s is dimensionless photons emitted per photon absorbed with 0 < Φ_s < 1; g_s is a dimensionless joint transmission-collection-detection factor; I_s = g_s B_s Φ_s is a detector signal in common units for both states"
  reference := "paired ref and agg states under matched acquisition; calibration means g_agg B_agg = g_ref B_ref; no thermodynamic standard state is introduced"

end AIEOBS
