/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Definitions module.

  Theory Card (statement_en): In the single-substrate Michaelis–Menten
  mechanism, imposing `d[ES]/dt ≈ 0` gives the quasi-steady-state rate
  `v = V_max S/(K_m + S)`, where `S` is substrate concentration and
  `V_max, K_m` are positive constants.

  This module fixes the declared mechanism and the algebraic notation:

  * `Mechanism` carries the rate constants `k₁` (association),
    `k₋₁` (dissociation) and `k₂` (catalysis), and the total enzyme
    concentration `E_T`, with explicit sign hypotheses;
  * `Mechanism.Km` is the Michaelis constant `K_m = (k₋₁ + k₂)/k₁`;
  * `Mechanism.Vmax` is the maximal rate `V_max = k₂ E_T`;
  * `Mechanism.esSteadyStateResidual` is the mass-action ES balance
    `d[ES]/dt = k₁ [E][S] − (k₋₁ + k₂)[ES]`;
  * `Mechanism.qssaES`, `Mechanism.qssaFreeEnzyme` and
    `Mechanism.qssaRate` are the algebraic QSSA concentrations and the
    rate `v = k₂ [ES]` obtained by solving the steady-state balance
    together with enzyme conservation `[E] + [ES] = E_T`;
  * `Mechanism.mmRate` is the Michaelis–Menten closed form
    `V_max S / (K_m + S)`;
  * `Mechanism.IsQSSAState` and `Mechanism.IsQSSATrajectory` package the
    steady-state balance and enzyme conservation at a state and along a
    concentration trajectory;
  * `Mechanism.steadyStateApproxOf` and `Mechanism.qssaRateLaw` reuse the
    shared kernel interfaces `ChemLean.Kernel.SteadyStateApprox` and
    `ChemLean.Kernel.RateLaw`.

  Units: concentrations are mol/L, rates mol/(L·s), `k₁` L/(mol·s) and
  `k₋₁, k₂` 1/s.  All quantities are real numbers; the units are a
  coherent molar system documented in `manifest.json` and `report.json`.
  The definitions introduce no physical premise beyond the declared
  mass-action mechanism; every sign condition is an explicit field.
-/
import ChemLean.Kernel.Kinetics

namespace QSSA

open ChemLean.Kernel

/-- The single-substrate Michaelis–Menten mechanism
`E + S ⇌ ES → E + P`.

`k1` is the association rate constant of `E + S → ES`, `km1` the
dissociation rate constant of `ES → E + S`, `k2` the catalytic rate
constant of `ES → E + P`, and `ET` the total enzyme concentration
(free plus complexed).  The dissociation rate is allowed to vanish;
`k1`, `k2` and `ET` are strictly positive.  These are the declared
kinetic sign conditions of the mechanism and are explicit fields, not
hidden typeclass assumptions. -/
structure Mechanism where
  /-- Association rate constant `k₁` (L·mol⁻¹·s⁻¹). -/
  k1 : ℝ
  /-- Explicit sign condition `k₁ > 0`. -/
  k1_pos : 0 < k1
  /-- Dissociation rate constant `k₋₁` (s⁻¹). -/
  km1 : ℝ
  /-- Explicit sign condition `k₋₁ ≥ 0`. -/
  km1_nonneg : 0 ≤ km1
  /-- Catalytic rate constant `k₂` (s⁻¹). -/
  k2 : ℝ
  /-- Explicit sign condition `k₂ > 0`. -/
  k2_pos : 0 < k2
  /-- Total enzyme concentration `E_T` (mol·L⁻¹). -/
  ET : ℝ
  /-- Explicit sign condition `E_T > 0`. -/
  ET_pos : 0 < ET

namespace Mechanism

variable (M : Mechanism)

/-- The Michaelis constant `K_m = (k₋₁ + k₂)/k₁` (mol·L⁻¹). -/
noncomputable def Km : ℝ := (M.km1 + M.k2) / M.k1

/-- The maximal rate `V_max = k₂ E_T` (mol·L⁻¹·s⁻¹). -/
noncomputable def Vmax : ℝ := M.k2 * M.ET

/-- The mass-action rate of change of the complex concentration:
`d[ES]/dt = k₁ [E][S] − k₋₁ [ES] − k₂ [ES]`. -/
noncomputable def esSteadyStateResidual (E S ES : ℝ) : ℝ :=
  M.k1 * E * S - (M.km1 + M.k2) * ES

/-- The quasi-steady-state complex concentration obtained by solving
`d[ES]/dt = 0` together with enzyme conservation:
`[ES]_qssa = E_T S/(K_m + S)`. -/
noncomputable def qssaES (S : ℝ) : ℝ :=
  M.ET * S / (M.Km + S)

/-- The quasi-steady-state free enzyme concentration
`[E]_qssa = E_T K_m/(K_m + S)`. -/
noncomputable def qssaFreeEnzyme (S : ℝ) : ℝ :=
  M.ET * M.Km / (M.Km + S)

/-- The quasi-steady-state reaction rate `v = k₂ [ES]_qssa`
(mol·L⁻¹·s⁻¹). -/
noncomputable def qssaRate (S : ℝ) : ℝ :=
  M.k2 * M.qssaES S

/-- The Michaelis–Menten closed form `v = V_max S/(K_m + S)`
(mol·L⁻¹·s⁻¹). -/
noncomputable def mmRate (S : ℝ) : ℝ :=
  M.Vmax * S / (M.Km + S)

/-- A single state `(E, S, ES)` is a QSSA state when the ES balance
vanishes and the enzyme is conserved. -/
noncomputable def IsQSSAState (E S ES : ℝ) : Prop :=
  M.esSteadyStateResidual E S ES = 0 ∧ E + ES = M.ET

/-- The trajectory-level ES rate process associated with concentration
trajectories of `E`, `S` and `ES`. -/
noncomputable def esRateProcess
    (E S ES : ConcentrationTrajectory) : ℝ → ℝ :=
  fun t => M.esSteadyStateResidual (E.conc t) (S.conc t) (ES.conc t)

/-- A triple of concentration trajectories is a QSSA trajectory when the
ES balance vanishes identically and the enzyme is conserved identically. -/
noncomputable def IsQSSATrajectory
    (E S ES : ConcentrationTrajectory) : Prop :=
  (∀ t, M.esSteadyStateResidual (E.conc t) (S.conc t) (ES.conc t) = 0) ∧
    (∀ t, E.conc t + ES.conc t = M.ET)

/-- The QSSA hypothesis packaged in the shared kernel marker
`ChemLean.Kernel.SteadyStateApprox`: the intermediate rate is the ES
mass-action balance and the caller supplies the proof that it vanishes
identically. -/
noncomputable def steadyStateApproxOf
    (E S ES : ConcentrationTrajectory)
    (hsteady : ∀ t, M.esRateProcess E S ES t = 0) : SteadyStateApprox :=
  { intermediateRate := M.esRateProcess E S ES
    isSteady := hsteady }

/-- `qssaRate` packaged as the shared kernel `RateLaw` interface. -/
noncomputable def qssaRateLaw : RateLaw :=
  { rate := fun S => M.qssaRate S }

end Mechanism

end QSSA
