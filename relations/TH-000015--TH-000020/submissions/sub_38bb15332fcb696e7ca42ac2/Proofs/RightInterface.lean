/-
  Proofs/LeftInterface.lean — source-annotated interface copy of TH-000020
  "Quasi-Steady-State Approximation" (准稳态近似), version 3.

  Source: theories/TH-000020/v3/submissions/sub_fba6407118bcdd0bc14a22ef
  Repo commit: 139fcf040c5d657a1430c6d311be8e83343b1497
  Accepted module: Theory (namespace QSSA)
  Kernel release: kernel-1.0.0; toolchain leanprover/lean4:v4.36.0.

  The declarations, signatures and proof texts below are copied verbatim from
  the accepted artifact's Definitions.lean, Proofs/Algebra.lean, Proofs.lean,
  Statements.lean and Theory.lean.  Only the local module imports
  (`import Definitions`, `import Proofs`, ...) are removed and replaced by the
  single kernel import, because both accepted artifacts declare the root module
  name `Theory` and cannot be imported simultaneously.  No declaration is
  renamed, weakened or strengthened.
-/
import ChemLean.Kernel.Kinetics



/- ===== source module: Definitions.lean ===== -/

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

/- ===== source module: Proofs/Algebra.lean ===== -/

/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Algebraic proof module.

  This module contains the elementary real algebra behind the
  Michaelis–Menten quasi-steady-state computation.  Nothing here is a
  physical premise: every statement follows from the definitions in
  `Definitions.lean` and from the explicit sign hypotheses carried by
  `Mechanism`.

  The key algebraic step is `steadyState_linear_factor`: the exact
  steady-state balance `d[ES]/dt = 0` together with enzyme conservation
  `[E] + [ES] = E_T` is the linear equation

      (k₁ S + k₋₁ + k₂) [ES] = k₁ E_T S,

  whose solution is `[ES] = E_T S/(K_m + S)`.  The identity
  `k₁ K_m = k₋₁ + k₂` (`k1_mul_Km`) converts between the two algebraic
  normal forms.
-/

namespace QSSA

namespace Mechanism

variable (M : Mechanism)

/-! ## Sign conditions and the defining identities of `K_m`, `V_max` -/

/-- The Michaelis constant is positive. -/
theorem Km_pos : 0 < M.Km := by
  unfold Km
  exact div_pos (add_pos_of_nonneg_of_pos M.km1_nonneg M.k2_pos) M.k1_pos

/-- The maximal rate is positive. -/
theorem Vmax_pos : 0 < M.Vmax := by
  unfold Vmax
  exact mul_pos M.k2_pos M.ET_pos

/-- The defining identity `k₁ K_m = k₋₁ + k₂` of the Michaelis constant. -/
theorem k1_mul_Km : M.k1 * M.Km = M.km1 + M.k2 := by
  unfold Km
  field_simp [ne_of_gt M.k1_pos]

/-- The association rate constant is nonzero. -/
theorem k1_ne_zero : M.k1 ≠ 0 := ne_of_gt M.k1_pos

/-- For nonnegative substrate the QSSA denominator `K_m + S` is positive. -/
theorem Km_denom_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.Km + S := by
  have hKm := M.Km_pos
  linarith

/-- For nonnegative substrate the QSSA denominator `K_m + S` is nonzero. -/
theorem Km_denom_ne_zero {S : ℝ} (hS : 0 ≤ S) : M.Km + S ≠ 0 :=
  ne_of_gt (M.Km_denom_pos hS)

/-- The steady-state denominator `k₁ S + k₋₁ + k₂` is positive for
nonnegative substrate. -/
theorem k1S_add_km_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.k1 * S + (M.km1 + M.k2) := by
  have h1 : 0 ≤ M.k1 * S := mul_nonneg (le_of_lt M.k1_pos) hS
  have h2 : 0 < M.km1 + M.k2 := add_pos_of_nonneg_of_pos M.km1_nonneg M.k2_pos
  linarith

/-- The steady-state denominator `k₁ S + k₋₁ + k₂` is nonzero for
nonnegative substrate. -/
theorem k1S_add_km_ne_zero {S : ℝ} (hS : 0 ≤ S) :
    M.k1 * S + (M.km1 + M.k2) ≠ 0 :=
  ne_of_gt (M.k1S_add_km_pos hS)

/-! ## Solving the exact steady-state balance -/

/-- Solving the exact steady-state balance with enzyme conservation gives
the linear factorisation `(k₁ S + k₋₁ + k₂) [ES] = k₁ E_T S`. -/
theorem steadyState_linear_factor {S E ES : ℝ}
    (hsteady : M.esSteadyStateResidual E S ES = 0)
    (hmass : E + ES = M.ET) :
    (M.k1 * S + (M.km1 + M.k2)) * ES = M.k1 * M.ET * S := by
  have hE : E = M.ET - ES := by linarith
  have h := hsteady
  unfold esSteadyStateResidual at h
  rw [hE] at h
  nlinarith

/-- The steady-state balance solved explicitly for the complex
concentration: `[ES] = k₁ E_T S/(k₁ S + k₋₁ + k₂)`. -/
theorem qssaES_eq_solved {S E ES : ℝ} (hS : 0 ≤ S)
    (hsteady : M.esSteadyStateResidual E S ES = 0)
    (hmass : E + ES = M.ET) :
    ES = M.k1 * M.ET * S / (M.k1 * S + (M.km1 + M.k2)) := by
  have hfac := M.steadyState_linear_factor hsteady hmass
  rw [eq_div_iff (M.k1S_add_km_ne_zero hS)]
  nlinarith

/-! ## The QSSA rate and the Michaelis–Menten closed form -/

/-- The QSSA rate is the Michaelis–Menten closed form
`V_max S/(K_m + S)`. -/
theorem qssaRate_eq_closedForm (S : ℝ) :
    M.qssaRate S = M.Vmax * S / (M.Km + S) := by
  unfold qssaRate qssaES Vmax
  ring

/-- The QSSA rate equals the Michaelis–Menten rate `mmRate`. -/
theorem qssaRate_eq_mmRate (S : ℝ) : M.qssaRate S = M.mmRate S := by
  unfold mmRate
  exact M.qssaRate_eq_closedForm S

/-- The QSSA complex concentration is positive for positive substrate. -/
theorem qssaES_pos {S : ℝ} (hS : 0 < S) : 0 < M.qssaES S := by
  unfold qssaES
  exact div_pos (mul_pos M.ET_pos hS) (M.Km_denom_pos (le_of_lt hS))

/-- The QSSA complex concentration is nonnegative for nonnegative
substrate. -/
theorem qssaES_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ M.qssaES S := by
  rcases eq_or_lt_of_le hS with h | h
  · rw [← h]
    unfold qssaES
    simp
  · exact le_of_lt (M.qssaES_pos h)

/-- The QSSA complex concentration is strictly below the total enzyme
concentration for nonnegative substrate. -/
theorem qssaES_lt_ET {S : ℝ} (hS : 0 ≤ S) : M.qssaES S < M.ET := by
  unfold qssaES
  rw [div_lt_iff₀ (M.Km_denom_pos hS)]
  have h : 0 < M.ET * M.Km := mul_pos M.ET_pos M.Km_pos
  nlinarith

/-- The QSSA free enzyme concentration is positive for nonnegative
substrate. -/
theorem qssaFreeEnzyme_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.qssaFreeEnzyme S := by
  unfold qssaFreeEnzyme
  exact div_pos (mul_pos M.ET_pos M.Km_pos) (M.Km_denom_pos hS)

/-- The QSSA free enzyme concentration is nonnegative for nonnegative
substrate. -/
theorem qssaFreeEnzyme_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ M.qssaFreeEnzyme S :=
  le_of_lt (M.qssaFreeEnzyme_pos hS)

/-- The QSSA concentrations satisfy enzyme conservation
`[E]_qssa + [ES]_qssa = E_T`. -/
theorem qssaES_add_freeEnzyme {S : ℝ} (hS : 0 ≤ S) :
    M.qssaFreeEnzyme S + M.qssaES S = M.ET := by
  unfold qssaFreeEnzyme qssaES
  have hden : M.Km + S ≠ 0 := M.Km_denom_ne_zero hS
  field_simp [hden]

/-! ## Positivity, monotonicity and saturation of the QSSA rate -/

/-- At zero substrate the QSSA rate vanishes. -/
theorem qssaRate_zero : M.qssaRate 0 = 0 := by
  unfold qssaRate qssaES
  simp

/-- The QSSA rate is positive for positive substrate. -/
theorem qssaRate_pos {S : ℝ} (hS : 0 < S) : 0 < M.qssaRate S := by
  unfold qssaRate
  exact mul_pos M.k2_pos (M.qssaES_pos hS)

/-- The QSSA rate is nonnegative for nonnegative substrate. -/
theorem qssaRate_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ M.qssaRate S := by
  rcases eq_or_lt_of_le hS with h | h
  · rw [← h]
    exact le_of_eq M.qssaRate_zero.symm
  · exact le_of_lt (M.qssaRate_pos h)

/-- The QSSA rate is bounded above by `V_max`. -/
theorem qssaRate_lt_Vmax {S : ℝ} (hS : 0 ≤ S) : M.qssaRate S < M.Vmax := by
  rw [M.qssaRate_eq_closedForm S]
  unfold Vmax
  rw [div_lt_iff₀ (M.Km_denom_pos hS)]
  have h : 0 < M.k2 * M.ET * M.Km := mul_pos (mul_pos M.k2_pos M.ET_pos) M.Km_pos
  nlinarith

/-- The QSSA rate difference in closed form; this is the algebraic core of
strict monotonicity in the substrate. -/
theorem qssaRate_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    M.qssaRate b - M.qssaRate a =
      M.k2 * M.ET * M.Km * (b - a) / ((M.Km + a) * (M.Km + b)) := by
  have hda := M.Km_denom_ne_zero ha
  have hdb := M.Km_denom_ne_zero hb
  unfold qssaRate qssaES
  field_simp [hda, hdb]
  ring

/-- The QSSA rate expressed as `V_max (1 − K_m/(S + K_m))`. -/
theorem qssaRate_one_sub {S : ℝ} (hS : 0 ≤ S) :
    M.qssaRate S = M.Vmax * (1 - M.Km / (S + M.Km)) := by
  rw [M.qssaRate_eq_closedForm S]
  have hden : S + M.Km ≠ 0 := by
    have h := M.Km_denom_ne_zero hS
    rwa [add_comm] at h
  rw [show M.Km + S = S + M.Km by ring]
  field_simp [hden]
  ring

end Mechanism

end QSSA

/- ===== source module: Proofs.lean ===== -/

/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Proof aggregator and kernel-interface lemmas.

  `Proofs.Algebra` contains the real-algebraic core.  This module exposes
  it as the single `Proofs` import used by `Statements`, and records how
  the local construction reuses the shared kernel interfaces
  `ChemLean.Kernel.SteadyStateApprox` and `ChemLean.Kernel.RateLaw`.
-/

namespace QSSA

open ChemLean.Kernel

namespace Mechanism

variable (M : Mechanism)

/-- The kernel `SteadyStateApprox` marker built from a trajectory
projects back to the ES rate process it was built from. -/
theorem steadyStateApproxOf_intermediateRate
    (E S ES : ConcentrationTrajectory)
    (h : ∀ t, M.esRateProcess E S ES t = 0) :
    (M.steadyStateApproxOf E S ES h).intermediateRate = M.esRateProcess E S ES :=
  rfl

/-- The kernel `SteadyStateApprox` marker built from a QSSA trajectory
has identically vanishing intermediate rate. -/
theorem steadyStateApproxOf_isSteady
    (E S ES : ConcentrationTrajectory)
    (h : ∀ t, M.esRateProcess E S ES t = 0) :
    ∀ t, (M.steadyStateApproxOf E S ES h).intermediateRate t = 0 :=
  fun t => (M.steadyStateApproxOf E S ES h).isSteady t

/-- The kernel `RateLaw` wrapper evaluates to `qssaRate`. -/
theorem qssaRateLaw_rate (S : ℝ) : M.qssaRateLaw.rate S = M.qssaRate S :=
  rfl

end Mechanism

end QSSA

/- ===== source module: Statements.lean ===== -/

/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Statements module: the results claimed by the Theory Card.

  Theory Card (statement_en): In the single-substrate Michaelis–Menten
  mechanism, imposing `d[ES]/dt ≈ 0` gives the quasi-steady-state rate
  `v = V_max S/(K_m + S)`, where `S` is substrate concentration and
  `V_max, K_m` are positive constants.  The approximation is not an exact
  identity for arbitrary initial conditions; it requires the intermediate
  to relax on a faster timescale than substrate depletion and does not
  cover cooperativity or time-dependent inhibition.

  Results:
  * `qssaES_eq_of_steadyState` — uniqueness of the QSSA complex
    concentration under the exact steady-state balance and enzyme
    conservation;
  * `qssa_residual_eq_zero` and `qssaState_isQSSAState` — existence and
    consistency of that QSSA state;
  * `qssaFreeEnzyme_eq` — the QSSA free-enzyme mass balance;
  * `qssa_rate_of_steadyState` — the primary rate law
    `v = k₂[ES] = V_max S/(K_m + S)`;
  * `qssa_rate_eq` and `qssa_rate_eq_mmRate` — the closed-form corollaries;
  * `qssaRate_strictMonoOn` and `qssaRate_tendsto_atTop` — monotonicity
    and saturation of the QSSA rate;
  * `not_steady_at_initialState` — the approximation is not an identity
    for arbitrary initial conditions (at `[ES] = 0` the balance is
    `k₁ E_T S ≠ 0` for `S > 0`);
  * `trajectory_rate_eq`, `trajectory_steadyStateApprox` — trajectory-level
    versions and the shared kernel `SteadyStateApprox` interface;
  * concrete non-triviality witnesses for the mechanism
    `k₁ = 1, k₋₁ = 1, k₂ = 2, E_T = 1`.

  The card's timescale-separation accuracy condition and the exclusion of
  cooperativity / time-dependent inhibition are scope boundaries, not
  theorem hypotheses; they are recorded in `report.json` (`premise_gaps`,
  `limitations`).  No additional physical bridge premise is introduced.
-/

namespace QSSA

open Filter

namespace Mechanism

variable (M : Mechanism)

/-! ## Uniqueness and existence of the QSSA state -/

/-- The QSSA complex concentration is the unique solution of the exact
steady-state balance `d[ES]/dt = 0` together with enzyme conservation
`[E] + [ES] = E_T`. -/
theorem qssaES_eq_of_steadyState {S E ES : ℝ} (hS : 0 ≤ S)
    (hmass : E + ES = M.ET)
    (hsteady : M.esSteadyStateResidual E S ES = 0) :
    ES = M.qssaES S := by
  rw [M.qssaES_eq_solved hS hsteady hmass]
  unfold qssaES
  have hden1 : M.k1 * S + (M.km1 + M.k2) ≠ 0 := M.k1S_add_km_ne_zero hS
  have hden2 : M.Km + S ≠ 0 := M.Km_denom_ne_zero hS
  rw [div_eq_div_iff hden1 hden2]
  rw [← M.k1_mul_Km]
  ring

/-- The QSSA complex concentration satisfies the steady-state balance
exactly when the free enzyme is `E_T - [ES]`. -/
theorem qssa_residual_eq_zero (S : ℝ) (hS : 0 ≤ S) :
    M.esSteadyStateResidual (M.ET - M.qssaES S) S (M.qssaES S) = 0 := by
  unfold esSteadyStateResidual qssaES
  rw [← M.k1_mul_Km]
  have hden : M.Km + S ≠ 0 := M.Km_denom_ne_zero hS
  field_simp [hden]
  ring

/-- The QSSA concentrations form a QSSA state: the ES balance vanishes and
the enzyme is conserved. -/
theorem qssaState_isQSSAState (S : ℝ) (hS : 0 ≤ S) :
    M.IsQSSAState (M.ET - M.qssaES S) S (M.qssaES S) :=
  ⟨M.qssa_residual_eq_zero S hS, by ring⟩

/-- The QSSA free enzyme concentration equals `E_T - [ES]_qssa`; in
particular the QSSA state satisfies enzyme conservation. -/
theorem qssaFreeEnzyme_eq (S : ℝ) (hS : 0 ≤ S) :
    M.qssaFreeEnzyme S = M.ET - M.qssaES S := by
  unfold qssaFreeEnzyme qssaES
  have hden : M.Km + S ≠ 0 := M.Km_denom_ne_zero hS
  field_simp [hden]
  ring

/-! ## The primary quasi-steady-state rate law -/

/-- **Main theorem.**  In the single-substrate Michaelis–Menten mechanism,
if the exact steady-state balance `d[ES]/dt = 0` holds and the enzyme is
conserved, then the quasi-steady-state rate `v = k₂ [ES]` equals the
Michaelis–Menten rate `V_max S/(K_m + S)`, where
`V_max = k₂ E_T` and `K_m = (k₋₁ + k₂)/k₁`. -/
theorem qssa_rate_of_steadyState {S E ES : ℝ} (hS : 0 ≤ S)
    (hmass : E + ES = M.ET)
    (hsteady : M.esSteadyStateResidual E S ES = 0) :
    M.k2 * ES = M.Vmax * S / (M.Km + S) := by
  have hES : ES = M.qssaES S := M.qssaES_eq_of_steadyState hS hmass hsteady
  rw [hES]
  exact M.qssaRate_eq_closedForm S

/-- The primary rate law in terms of the packaged QSSA-state predicate. -/
theorem qssa_rate_of_isQSSAState {S E ES : ℝ} (hS : 0 ≤ S)
    (h : M.IsQSSAState E S ES) :
    M.k2 * ES = M.Vmax * S / (M.Km + S) :=
  M.qssa_rate_of_steadyState hS h.2 h.1

/-- The closed-form QSSA rate law, obtained as a corollary of the primary
theorem applied at the QSSA state. -/
theorem qssa_rate_eq (S : ℝ) (hS : 0 ≤ S) :
    M.qssaRate S = M.Vmax * S / (M.Km + S) := by
  have hsteady := M.qssa_residual_eq_zero S hS
  have hmass : (M.ET - M.qssaES S) + M.qssaES S = M.ET := by ring
  have h := M.qssa_rate_of_steadyState hS hmass hsteady
  simpa [qssaRate] using h

/-- The QSSA rate equals the Michaelis–Menten closed-form rate `mmRate`. -/
theorem qssa_rate_eq_mmRate (S : ℝ) (hS : 0 ≤ S) :
    M.qssaRate S = M.mmRate S := by
  rw [M.qssa_rate_eq S hS]
  rfl

/-! ## Shape of the QSSA rate: monotonicity and saturation -/

/-- The QSSA rate is strictly increasing in the substrate concentration on
the physically admissible domain `S ≥ 0`. -/
theorem qssaRate_strictMonoOn :
    StrictMonoOn (fun S : ℝ => M.qssaRate S) (Set.Ici 0) := by
  intro a ha b hb hab
  have hdiff := M.qssaRate_diff (a := a) (b := b) ha hb
  have hnum : 0 < M.k2 * M.ET * M.Km * (b - a) := by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hk : 0 < M.k2 * M.ET * M.Km := mul_pos (mul_pos M.k2_pos M.ET_pos) M.Km_pos
    exact mul_pos hk hba
  have hden : 0 < (M.Km + a) * (M.Km + b) :=
    mul_pos (M.Km_denom_pos ha) (M.Km_denom_pos hb)
  have hpos : 0 < M.qssaRate b - M.qssaRate a := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

/-- The QSSA rate saturates at `V_max` as the substrate concentration tends
to infinity. -/
theorem qssaRate_tendsto_atTop :
    Filter.Tendsto (fun S : ℝ => M.qssaRate S) Filter.atTop (nhds M.Vmax) := by
  have hden : Filter.Tendsto (fun S : ℝ => S + M.Km) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add tendsto_id tendsto_const_nhds
  have hsmall : Filter.Tendsto (fun S : ℝ => M.Km / (S + M.Km)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hlim : Filter.Tendsto (fun S : ℝ => 1 - M.Km / (S + M.Km)) Filter.atTop
      (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hsmall
  have hlim' : Filter.Tendsto (fun S : ℝ => M.Vmax * (1 - M.Km / (S + M.Km)))
      Filter.atTop (nhds (M.Vmax * (1 - 0))) :=
    tendsto_const_nhds.mul hlim
  have heq : (fun S : ℝ => M.qssaRate S) =ᶠ[Filter.atTop]
      (fun S : ℝ => M.Vmax * (1 - M.Km / (S + M.Km))) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with S hS
    exact M.qssaRate_one_sub (le_of_lt hS)
  have h := Filter.Tendsto.congr' heq.symm hlim'
  simpa using h

/-! ## Failure of the QSSA condition at arbitrary initial data -/

/-- At the initial state with no complex, the ES balance reduces to
`d[ES]/dt = k₁ E_T S`.  This is the formal statement that the QSSA
condition is not an identity for arbitrary initial conditions. -/
theorem esResidual_initialState (S : ℝ) :
    M.esSteadyStateResidual M.ET S 0 = M.k1 * M.ET * S := by
  unfold esSteadyStateResidual
  ring

/-- The steady-state condition fails at the initial state `[ES] = 0` for
positive substrate concentration. -/
theorem not_steady_at_initialState {S : ℝ} (hS : 0 < S) :
    M.esSteadyStateResidual M.ET S 0 ≠ 0 := by
  rw [M.esResidual_initialState S]
  have hk : 0 < M.k1 * M.ET := mul_pos M.k1_pos M.ET_pos
  exact ne_of_gt (mul_pos hk hS)

/-! ## Trajectory-level formulation -/

/-- Trajectory-level QSSA rate law: a concentration trajectory satisfying
the steady-state balance and enzyme conservation identically has the
Michaelis–Menten rate at every time. -/
theorem trajectory_rate_eq
    (E S ES : ChemLean.Kernel.ConcentrationTrajectory)
    (hS : ∀ t, 0 ≤ S.conc t)
    (h : M.IsQSSATrajectory E S ES) (t : ℝ) :
    M.k2 * ES.conc t = M.Vmax * S.conc t / (M.Km + S.conc t) :=
  M.qssa_rate_of_steadyState (S := S.conc t) (E := E.conc t) (ES := ES.conc t)
    (hS t) (h.2 t) (h.1 t)

/-- The QSSA hypothesis on a trajectory, repackaged as the shared kernel
`ChemLean.Kernel.SteadyStateApprox` marker. -/
theorem trajectory_steadyStateApprox
    (E S ES : ChemLean.Kernel.ConcentrationTrajectory)
    (h : M.IsQSSATrajectory E S ES) :
    ∀ t, (M.steadyStateApproxOf E S ES h.1).intermediateRate t = 0 :=
  M.steadyStateApproxOf_isSteady E S ES h.1

end Mechanism

/-! ## Concrete non-triviality witnesses

The mechanism `k₁ = 1`, `k₋₁ = 1`, `k₂ = 2`, `E_T = 1` has
`K_m = 3` and `V_max = 2`.  The evaluations below are non-definitional
arithmetic checks that the main constructions are non-empty and produce
non-trivial numerical values. -/
namespace Examples

/-- A concrete mechanism with `k₁ = 1`, `k₋₁ = 1`, `k₂ = 2`, `E_T = 1`. -/
def exampleMechanism : Mechanism where
  k1 := 1
  k1_pos := by norm_num
  km1 := 1
  km1_nonneg := by norm_num
  k2 := 2
  k2_pos := by norm_num
  ET := 1
  ET_pos := by norm_num

/-- For the example mechanism, `K_m = 3`. -/
theorem exampleMechanism_Km : exampleMechanism.Km = 3 := by
  unfold exampleMechanism Mechanism.Km
  norm_num

/-- For the example mechanism, `V_max = 2`. -/
theorem exampleMechanism_Vmax : exampleMechanism.Vmax = 2 := by
  unfold exampleMechanism Mechanism.Vmax
  norm_num

/-- The example QSSA complex concentration at `S = 3` is `1/2`. -/
theorem exampleMechanism_qssaES_three : exampleMechanism.qssaES 3 = 1 / 2 := by
  unfold exampleMechanism Mechanism.qssaES Mechanism.Km
  norm_num

/-- The example QSSA rate at `S = 3` is `1`. -/
theorem exampleMechanism_rate_three : exampleMechanism.qssaRate 3 = 1 := by
  unfold exampleMechanism Mechanism.qssaRate Mechanism.qssaES Mechanism.Km
  norm_num

/-- The example QSSA rate at `S = 6` is `4/3`. -/
theorem exampleMechanism_rate_six : exampleMechanism.qssaRate 6 = 4 / 3 := by
  unfold exampleMechanism Mechanism.qssaRate Mechanism.qssaES Mechanism.Km
  norm_num

/-- The example rate at `S = 3` is nonzero: a non-trivial numerical value,
not a definitional identity. -/
theorem exampleMechanism_rate_ne_zero : exampleMechanism.qssaRate 3 ≠ 0 := by
  rw [exampleMechanism_rate_three]
  norm_num

/-- The example QSSA state at `S = 3` is physically non-degenerate: both
the free enzyme and the complex have positive concentration. -/
theorem exampleMechanism_qssa_state_nontrivial :
    0 < exampleMechanism.qssaES 3 ∧ 0 < exampleMechanism.qssaFreeEnzyme 3 :=
  ⟨exampleMechanism.qssaES_pos (by norm_num),
    exampleMechanism.qssaFreeEnzyme_pos (by norm_num)⟩

/-- The example QSSA free enzyme concentration at `S = 3` is `1/2`. -/
theorem exampleMechanism_freeEnzyme_three : exampleMechanism.qssaFreeEnzyme 3 = 1 / 2 := by
  unfold exampleMechanism Mechanism.qssaFreeEnzyme Mechanism.Km
  norm_num

/-- A concrete instance of the primary rate law: at `S = 3` with
`[ES] = [E] = 1/2`, the steady-state rate is `1 = V_max·3/(K_m+3)`. -/
theorem exampleMechanism_main_instance :
    exampleMechanism.k2 * (1 / 2) =
      exampleMechanism.Vmax * 3 / (exampleMechanism.Km + 3) := by
  refine exampleMechanism.qssa_rate_of_steadyState (S := 3) (E := 1 / 2) (ES := 1 / 2)
    ?_ ?_ ?_
  · norm_num
  · norm_num [exampleMechanism]
  · unfold exampleMechanism Mechanism.esSteadyStateResidual
    norm_num

/-- A concrete instance of the uniqueness statement: at `S = 3` with
`[ES] = [E] = 1/2`, the steady-state balance and conservation force
`[ES] = qssaES 3`. -/
theorem exampleMechanism_uniqueness_instance :
    (1 / 2 : ℝ) = exampleMechanism.qssaES 3 := by
  refine exampleMechanism.qssaES_eq_of_steadyState (S := 3) (E := 1 / 2) (ES := 1 / 2)
    ?_ ?_ ?_
  · norm_num
  · norm_num [exampleMechanism]
  · unfold exampleMechanism Mechanism.esSteadyStateResidual
    norm_num

/-- A concrete instance of the existence/consistency statement: the QSSA
state `[E] = [ES] = 1/2` at `S = 3` has zero ES balance. -/
theorem exampleMechanism_residual_qssa :
    exampleMechanism.esSteadyStateResidual (1 / 2) 3 (1 / 2) = 0 := by
  unfold exampleMechanism Mechanism.esSteadyStateResidual
  norm_num

/-- The example Michaelis–Menten closed form at `S = 3` is `1`. -/
theorem exampleMechanism_mmRate_three : exampleMechanism.mmRate 3 = 1 := by
  unfold exampleMechanism Mechanism.mmRate Mechanism.Km Mechanism.Vmax
  norm_num

/-- The example QSSA state satisfies the packaged QSSA predicate. -/
theorem exampleMechanism_isQSSAState :
    exampleMechanism.IsQSSAState (1 / 2) 3 (1 / 2) := by
  constructor
  · unfold exampleMechanism Mechanism.esSteadyStateResidual
    norm_num
  · unfold exampleMechanism
    norm_num

/-- A concrete instance of the packaged primary rate law. -/
theorem exampleMechanism_rate_of_state :
    exampleMechanism.k2 * (1 / 2) =
      exampleMechanism.Vmax * 3 / (exampleMechanism.Km + 3) :=
  exampleMechanism.qssa_rate_of_isQSSAState (by norm_num) exampleMechanism_isQSSAState

/-- Constant trajectory of the free enzyme `[E] = 1/2`. -/
noncomputable def exampleETrajectory : ChemLean.Kernel.ConcentrationTrajectory :=
  { conc := fun _ => 1 / 2 }

/-- Constant trajectory of the substrate `[S] = 3`. -/
noncomputable def exampleSTrajectory : ChemLean.Kernel.ConcentrationTrajectory :=
  { conc := fun _ => 3 }

/-- Constant trajectory of the complex `[ES] = 1/2`. -/
noncomputable def exampleESTrajectory : ChemLean.Kernel.ConcentrationTrajectory :=
  { conc := fun _ => 1 / 2 }

/-- The constant trajectory triple is a QSSA trajectory. -/
theorem exampleTrajectory_isQSSA :
    exampleMechanism.IsQSSATrajectory exampleETrajectory exampleSTrajectory
      exampleESTrajectory := by
  constructor
  · intro t
    unfold exampleMechanism Mechanism.esSteadyStateResidual
      exampleETrajectory exampleSTrajectory exampleESTrajectory
    norm_num
  · intro t
    unfold exampleMechanism exampleETrajectory exampleESTrajectory
    norm_num

/-- A concrete instance of the trajectory-level rate law. -/
theorem exampleTrajectory_rate (t : ℝ) :
    exampleMechanism.k2 * exampleESTrajectory.conc t =
      exampleMechanism.Vmax * exampleSTrajectory.conc t /
        (exampleMechanism.Km + exampleSTrajectory.conc t) :=
  exampleMechanism.trajectory_rate_eq exampleETrajectory exampleSTrajectory
    exampleESTrajectory (fun t => by
      unfold exampleSTrajectory
      norm_num) exampleTrajectory_isQSSA t

/-- The example QSSA rate is strictly increasing between `S = 3` and
`S = 6`. -/
theorem exampleMechanism_rate_strictMono :
    exampleMechanism.qssaRate 3 < exampleMechanism.qssaRate 6 := by
  have h := exampleMechanism.qssaRate_strictMonoOn
    (show (3 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (6 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num : (3 : ℝ) < 6)
  simpa [exampleMechanism_rate_three, exampleMechanism_rate_six] using h

/-- The example QSSA rate is bounded above by `V_max = 2`. -/
theorem exampleMechanism_bounded (S : ℝ) (hS : 0 ≤ S) :
    exampleMechanism.qssaRate S < 2 := by
  have h := exampleMechanism.qssaRate_lt_Vmax hS
  simpa [exampleMechanism_Vmax] using h

/-- At the initial state `[ES] = 0` with `S = 3`, the example ES balance
equals `3`, so the steady-state condition is not an identity. -/
theorem exampleMechanism_initial_residual :
    exampleMechanism.esSteadyStateResidual exampleMechanism.ET 3 0 = 3 := by
  unfold exampleMechanism Mechanism.esSteadyStateResidual
  norm_num

/-- The example mechanism's initial state violates the QSSA condition, so
the main theorem's hypothesis is not automatic. -/
theorem exampleMechanism_initial_not_steady :
    exampleMechanism.esSteadyStateResidual exampleMechanism.ET 3 0 ≠ 0 :=
  Mechanism.not_steady_at_initialState exampleMechanism (S := 3) (by norm_num)

end Examples

end QSSA

/- ===== source module: Theory.lean ===== -/

/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Root module of the formalization artifact.

  Theory Card (statement_en): In the single-substrate Michaelis–Menten
  mechanism, imposing `d[ES]/dt ≈ 0` gives the quasi-steady-state rate
  `v = V_max S/(K_m + S)`, where `S` is substrate concentration and
  `V_max, K_m` are positive constants.  The card formalizes this algebraic
  consequence for the declared mechanism.  The approximation is not an
  exact identity for arbitrary initial conditions; it requires the
  intermediate to relax on a faster timescale than substrate depletion and
  does not cover cooperativity or time-dependent inhibition.

  Module layout:
  * `Definitions` — the Michaelis–Menten `Mechanism` with rate constants
    `k₁, k₋₁, k₂` and total enzyme `E_T`; `K_m`, `V_max`; the mass-action
    ES balance `esSteadyStateResidual`; the QSSA concentrations
    `qssaES`, `qssaFreeEnzyme` and rate `qssaRate`; the closed form
    `mmRate`; the state/trajectory predicates `IsQSSAState`,
    `IsQSSATrajectory`; and adapters `steadyStateApproxOf`,
    `qssaRateLaw` to the shared kernel interfaces.
  * `Proofs.Algebra` — the elementary real algebra: positivity of `K_m`
    and `V_max`, the factorisation
    `(k₁ S + k₋₁ + k₂)[ES] = k₁ E_T S`, the explicit solution for `[ES]`,
    range and monotonicity algebra, and the saturation identity.
  * `Proofs` — the algebraic core plus the kernel-interface projection
    lemmas for `SteadyStateApprox` and `RateLaw`.
  * `Statements` — uniqueness and existence of the QSSA state, the primary
    rate law `v = V_max S/(K_m + S)`, its closed-form and `mmRate`
    corollaries, trajectory-level versions, strict monotonicity and
    saturation, the failure of the steady-state condition at the initial
    state, and concrete non-triviality witnesses.

  Scope notes: the card's timescale-separation accuracy statement and the
  exclusion of cooperativity / time-dependent inhibition are scope
  boundaries, not re-derived dynamical error estimates.  They are recorded
  in `report.json` (`premise_gaps`, `limitations`).  No additional physical
  bridge premise is introduced.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0,
  matching the task payload.  The artifact imports only
  `ChemLean.Kernel.Kinetics`; it deliberately avoids the umbrella Mathlib
  module so that validation stays within the compile-time budget.

  RELATION-ARTIFACT NOTE (task job_1eefd44d2d29db5235af64be): this file is the
  right endpoint interface of a relation artifact comparing TH-000015
  (Competitive Inhibition) with TH-000020 (Quasi-Steady-State Approximation).
  It is reproduced verbatim (declarations, signatures and proof texts unchanged)
  from theories/TH-000020/v3/submissions/sub_b748df5924b3854585235bdb
  (repo commit 43286ce637af1c6b9a0c803d16e53bc8d5b88511), namespace `QSSA`.
-/