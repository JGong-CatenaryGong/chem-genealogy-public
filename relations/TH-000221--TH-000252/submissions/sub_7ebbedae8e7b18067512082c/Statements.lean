/-
  Public statements, concrete non-empty witnesses and compatibility boundaries
  for the relation package TH-000221 × TH-000252.

  Primary declaration: `ChemRelation.Result`.

  Summary of the relation proved here (`conditionalComposition` with
  cross-gauge observational equivalence):
  * Under the explicit bridge premise B1 (`bridgePremise`: AIES environment
    potentials `U_sol`, `U_agg` are functions `f_sol`, `f_agg` of the gauge-
    invariant nuclear marginal density `EXF.marginalDensity (Ψ q)`), EXF exact
    factorization and partial normalization hold at every non-nodal slice in
    every phase gauge, and AIES effective-potential order, sublevel-domain
    inclusion and barrier monotonicity hold and are independent of the EXF
    phase field `S` and gauge parameter `θ`.
  * The factorization pair `(χ, Φ)` itself IS gauge dependent: at gauge
    `θ(q) = πħ` it differs strictly from the reference pair even though all
    marginal-density-derived AIES observables are unchanged.
  * Candidate bridges B3 (phase-sensitive potentials stay gauge invariant),
    B4 (sublevel domains coincide with non-nodal support) and B5 (strict
    barrier increase is forced, or result/model equivalence holds) are refuted
    by explicit counterexamples below and in `Proofs.lean`.
-/
import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChemRelation

noncomputable section

/-- **Primary relation declaration.**  For one nuclear-configuration type `Q`
    shared by EXF (as fixed-time configuration index `ι = Q`) and AIES (as
    configuration space), an electronic complex normed space `E`, a nonzero
    `hb`, and a non-nodal wavefunction family `Ψ`:

    - EXF exact factorization, partial normalization `‖Φ‖ = 1` and marginal
      identity `‖χ‖² = marginalDensity` hold for the reference pair and for the
      gauge-transformed pair (`EXF.exact_factorization`, `EXF.gauge_invariance`);
    - under bridge premise B1 (`hBridge`) and AIES's own hypotheses `hU` and
      `BarrierFinite` at `E_cut`, AIES's potential order, domain inclusion and
      barrier monotonicity hold (`ChemLean.AIES.effectivePotential_sol_le_agg`,
      `ChemLean.AIES.accessible_agg_subset_sol`,
      `ChemLean.AIES.barrier_sol_le_agg`);
    - AIES sublevel domains and barriers computed from `marginalPotential` of
      the gauged nuclear amplitudes are independent of the phase and gauge
      functions. -/
theorem Result {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hb : ℝ) (hhb : hb ≠ 0) (S θ : Q → ℝ) (Ψ : Q → E) (hΨ : ∀ q, Ψ q ≠ 0)
    (F0 U_sol U_agg : ChemLean.AIES.Potential Q) (C : Set Q) (F_R E_cut : ℝ)
    (f_sol f_agg : ℝ → ℝ)
    (hBridge : bridgePremise U_sol U_agg f_sol f_agg Ψ)
    (hU : ∀ q, U_sol q ≤ U_agg q)
    (hSolFinite : ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential F0 U_sol) F_R
      (ChemLean.AIES.accessibleDomain F0 U_sol E_cut) C)
    (hAggFinite : ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential F0 U_agg) F_R
      (ChemLean.AIES.accessibleDomain F0 U_agg E_cut) C) :
    bridgePremise U_sol U_agg f_sol f_agg Ψ ∧
      ResultStatement hb S θ Ψ F0 U_sol U_agg C F_R E_cut f_sol f_agg :=
  ⟨hBridge, result hb hhb S θ Ψ hΨ F0 U_sol U_agg C F_R E_cut f_sol f_agg
    hBridge hU hSolFinite hAggFinite⟩

/-! ## Non-empty concrete witnesses with explicit numerical values -/

/-- Physical reduced Planck constant from left's kernel convention applied to
    the left witness constants record (`h = 1`, so `hb = 1/(2π)`). -/
def witHb : ℝ := EXF.hbar EXF.witnessConstants

/-- Reference phase field `S(q) = 0`. -/
def witS : ℝ → ℝ := fun _ => 0

/-- Non-trivial gauge field `θ(q) = π · hb` (unit phase `-1`). -/
def witθ : ℝ → ℝ := fun _ => Real.pi * witHb

/-- Non-nodal electronic wavefunction family `Ψ(q) = q + i` in `E = ℂ`. -/
def witΨ : ℝ → ℂ := fun q => (q : ℂ) + Complex.I

/-- Reference free energy `F0 = 0`. -/
def witF0 : ChemLean.AIES.Potential ℝ := fun _ => 0

/-- Marginal-density potential map for the sol environment, `f_sol(x) = x`. -/
def witFsol : ℝ → ℝ := fun x => x

/-- Marginal-density potential map for the agg environment, `f_agg(x) = 2x`. -/
def witFagg : ℝ → ℝ := fun x => 2 * x

/-- Sol environment potential built from the EXF amplitude field. -/
def witUsol : ChemLean.AIES.Potential ℝ :=
  marginalPotential witFsol (ampField witHb witS witΨ)

/-- Agg environment potential built from the EXF amplitude field. -/
def witUagg : ChemLean.AIES.Potential ℝ :=
  marginalPotential witFagg (ampField witHb witS witΨ)

/-- Energy cutoff `E = 2`. -/
def witE : ℝ := 2

/-- Common reactant reference `F_R = 0`. -/
def witFR : ℝ := 0

/-- Funnel `C = univ`. -/
def witC : Set ℝ := Set.univ

lemma wit_hb_ne : witHb ≠ 0 := EXF.hbar_ne_zero EXF.witnessConstants

lemma wit_Psi_ne : ∀ q, witΨ q ≠ 0 := by
  intro q h
  have him := congrArg Complex.im h
  norm_num [witΨ] at him

lemma wit_marginal : ∀ q, EXF.marginalDensity (witΨ q) = q ^ 2 + 1 := by
  intro q
  unfold EXF.marginalDensity
  rw [Complex.sq_norm]
  simp [witΨ, Complex.normSq_apply]
  ring

lemma wit_Usol_eq (q : ℝ) : witUsol q = q ^ 2 + 1 := by
  have h := congrFun (marginalPotential_ampField witFsol witHb witS witΨ) q
  calc witUsol q = marginalPotential witFsol (ampField witHb witS witΨ) q := rfl
    _ = witFsol (EXF.marginalDensity (witΨ q)) := h
    _ = q ^ 2 + 1 := by simp only [witFsol, wit_marginal]

lemma wit_Uagg_eq (q : ℝ) : witUagg q = 2 * (q ^ 2 + 1) := by
  have h := congrFun (marginalPotential_ampField witFagg witHb witS witΨ) q
  calc witUagg q = marginalPotential witFagg (ampField witHb witS witΨ) q := rfl
    _ = witFagg (EXF.marginalDensity (witΨ q)) := h
    _ = 2 * (q ^ 2 + 1) := by simp only [witFagg, wit_marginal]

lemma wit_Fsol_eff (q : ℝ) :
    ChemLean.AIES.effectivePotential witF0 witUsol q = q ^ 2 + 1 := by
  simp [ChemLean.AIES.effectivePotential, witF0, wit_Usol_eq q]

lemma wit_Fagg_eff (q : ℝ) :
    ChemLean.AIES.effectivePotential witF0 witUagg q = 2 * (q ^ 2 + 1) := by
  simp [ChemLean.AIES.effectivePotential, witF0, wit_Uagg_eq q]

lemma wit_hU : ∀ q, witUsol q ≤ witUagg q := by
  intro q
  rw [wit_Usol_eq, wit_Uagg_eq]
  nlinarith [sq_nonneg q]

lemma wit_0_sol : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witF0 witUsol witE := by
  simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    Set.mem_ofPred_eq, witE, wit_Fsol_eff]
  norm_num

lemma wit_1_sol : (1 : ℝ) ∈ ChemLean.AIES.accessibleDomain witF0 witUsol witE := by
  simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    Set.mem_ofPred_eq, witE, wit_Fsol_eff]
  norm_num

lemma wit_0_agg : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witF0 witUagg witE := by
  simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    Set.mem_ofPred_eq, witE, wit_Fagg_eff]
  norm_num

lemma wit_1_not_agg : (1 : ℝ) ∉ ChemLean.AIES.accessibleDomain witF0 witUagg witE := by
  simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    Set.mem_ofPred_eq, witE, wit_Fagg_eff]
  norm_num

lemma wit_sol_finite : ChemLean.AIES.BarrierFinite
    (ChemLean.AIES.effectivePotential witF0 witUsol) witFR
    (ChemLean.AIES.accessibleDomain witF0 witUsol witE) witC := by
  constructor
  · exact ⟨0, wit_0_sol, Set.mem_univ 0⟩
  · refine ⟨0, ?_⟩
    rintro y ⟨q, _, rfl⟩
    simp only [witFR, sub_zero, wit_Fsol_eff]
    nlinarith [sq_nonneg q]

lemma wit_agg_finite : ChemLean.AIES.BarrierFinite
    (ChemLean.AIES.effectivePotential witF0 witUagg) witFR
    (ChemLean.AIES.accessibleDomain witF0 witUagg witE) witC := by
  constructor
  · exact ⟨0, wit_0_agg, Set.mem_univ 0⟩
  · refine ⟨0, ?_⟩
    rintro y ⟨q, _, rfl⟩
    simp only [witFR, sub_zero, wit_Fagg_eff]
    nlinarith [sq_nonneg q]

/-- **Non-empty concrete witness for `ChemRelation.Result`.**  The bridge
    premise is not assumed here: it is discharged by
    `bridgePremise_marginalPotential`, all left non-nodal hypotheses are proved
    for `Ψ(q) = q + i`, and all AIES hypotheses are proved for the induced
    potentials and cutoff `E = 2`. -/
theorem witness_Result :
    bridgePremise witUsol witUagg witFsol witFagg witΨ ∧
      ResultStatement witHb witS witθ witΨ witF0 witUsol witUagg witC witFR witE
        witFsol witFagg :=
  Result witHb wit_hb_ne witS witθ witΨ wit_Psi_ne witF0 witUsol witUagg witC
    witFR witE witFsol witFagg
    (bridgePremise_marginalPotential witFsol witFagg witHb witS witΨ)
    wit_hU wit_sol_finite wit_agg_finite

lemma wit_Bsol_val :
    ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential witF0 witUsol) witFR
      (ChemLean.AIES.accessibleDomain witF0 witUsol witE) witC = (1 : WithTop ℝ) := by
  unfold ChemLean.AIES.barrier
  apply le_antisymm
  · apply csInf_le
    · exact ChemLean.AIES.bddBelow_withTop_of_bddBelow wit_sol_finite.bddBelow
    · refine ⟨0, ⟨wit_0_sol, Set.mem_univ 0⟩, ?_⟩
      simp only [wit_Fsol_eff, witFR]
      norm_num
  · apply le_csInf
    · exact wit_sol_finite.nonempty.image _
    · rintro y ⟨q, _, rfl⟩
      have hle : (1 : ℝ) ≤ q ^ 2 + 1 - witFR := by
        rw [witFR]
        nlinarith [sq_nonneg q]
      simp only [wit_Fsol_eff]
      simpa using (WithTop.coe_le_coe.mpr hle)

lemma wit_Bagg_val :
    ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential witF0 witUagg) witFR
      (ChemLean.AIES.accessibleDomain witF0 witUagg witE) witC = (2 : WithTop ℝ) := by
  unfold ChemLean.AIES.barrier
  apply le_antisymm
  · apply csInf_le
    · exact ChemLean.AIES.bddBelow_withTop_of_bddBelow wit_agg_finite.bddBelow
    · refine ⟨0, ⟨wit_0_agg, Set.mem_univ 0⟩, ?_⟩
      simp only [wit_Fagg_eff, witFR]
      norm_num
  · apply le_csInf
    · exact wit_agg_finite.nonempty.image _
    · rintro y ⟨q, _, rfl⟩
      have hle : (2 : ℝ) ≤ 2 * (q ^ 2 + 1) - witFR := by
        rw [witFR]
        nlinarith [sq_nonneg q]
      simp only [wit_Fagg_eff]
      simpa using (WithTop.coe_le_coe.mpr hle)

/-- Explicit non-trivial values of the witness: marginal density `q² + 1` at
    `q = 1` equals `2`; sublevel domains satisfy strict inclusion with
    `0 ∈ D_agg(2)` and `1 ∈ D_sol(2)` but `1 ∉ D_agg(2)`; barriers are `1` and
    `2`, so in this instance strict barrier increase `1 < 2` holds (though it
    is not part of the general relation statement). -/
theorem witness_domain_and_barrier_values :
    EXF.marginalDensity (witΨ 1) = 2 ∧
      (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witF0 witUagg witE ∧
      (1 : ℝ) ∈ ChemLean.AIES.accessibleDomain witF0 witUsol witE ∧
      (1 : ℝ) ∉ ChemLean.AIES.accessibleDomain witF0 witUagg witE ∧
      ¬ (ChemLean.AIES.accessibleDomain witF0 witUsol witE ⊆
          ChemLean.AIES.accessibleDomain witF0 witUagg witE) ∧
      ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential witF0 witUsol) witFR
        (ChemLean.AIES.accessibleDomain witF0 witUsol witE) witC = (1 : WithTop ℝ) ∧
      ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential witF0 witUagg) witFR
        (ChemLean.AIES.accessibleDomain witF0 witUagg witE) witC = (2 : WithTop ℝ) := by
  refine ⟨by rw [wit_marginal]; norm_num, wit_0_agg, wit_1_sol, wit_1_not_agg,
    ?_, wit_Bsol_val, wit_Bagg_val⟩
  intro hsub
  exact wit_1_not_agg (hsub wit_1_sol)

/-- At the witness gauge `θ(q) = πħ`, both `χ` and `Φ` at `q = 1` strictly
    change from their reference values (via `gauged_pair_differs_at_pi_gauge`),
    while their squared norms and the AIES barriers are unchanged. -/
theorem witness_pair_gauge_distinction :
    gaugedChi witHb witθ witS witΨ 1 ≠ EXF.chi witHb witS witΨ 1 ∧
      gaugedPhi witHb witθ witS witΨ 1 ≠ EXF.phi witHb witS witΨ 1 ∧
      ‖gaugedChi witHb witθ witS witΨ 1‖ ^ 2 = 2 ∧
      ‖gaugedPhi witHb witθ witS witΨ 1‖ = 1 ∧
      (marginalPotential witFsol (gaugedChi witHb witθ witS witΨ) = witUsol) := by
  have hdiff := gauged_pair_differs_at_pi_gauge witHb wit_hb_ne witS witΨ wit_Psi_ne 1
  refine ⟨hdiff.1, hdiff.2.1, ?_, ?_, ?_⟩
  · rw [gaugedChi_norm_sq_eq_marginalDensity witHb wit_hb_ne witθ witS witΨ wit_Psi_ne 1,
      wit_marginal]
    norm_num
  · exact (EXF.gauge_invariance witHb wit_hb_ne witΨ wit_Psi_ne witS witθ).2.1 1
  · exact (marginalPotential_gauged_eq_of_bridge witUsol witUagg witFsol witFagg
      witHb wit_hb_ne witS witθ witΨ wit_Psi_ne
      (bridgePremise_marginalPotential witFsol witFagg witHb witS witΨ)).1

end

end ChemRelation
