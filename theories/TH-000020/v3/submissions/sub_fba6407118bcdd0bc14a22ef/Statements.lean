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
import Proofs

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
