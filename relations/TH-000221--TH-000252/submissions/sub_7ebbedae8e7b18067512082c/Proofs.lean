/-
  Proofs for the conditional composition and gauge-observable equivalence between

    TH-000221 (EXF: exact factorization of the electron–nuclear wavefunction)
    TH-000252 (ChemLean.AIES: aggregation structure to accessible-configuration
               confinement)

  Every cross-theory conclusion is derived from the two accepted interface
  copies (`Proofs.LeftInterface`, `Proofs.RightInterface`) under the explicit
  hypotheses stated in each theorem.  The bridge `bridgePremise` (B1) is kept as
  an explicit hypothesis; candidate bridges B3, B4 and B5 are refuted below by
  concrete counterexamples, never assumed.
-/
import Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChemRelation

noncomputable section

/-! ## 1. Marginal density identities and bridge alignment -/

/-- Squared norm of the EXF nuclear amplitude field equals the nuclear marginal
    density, via `EXF.nuclearAmplitude_marginal`. -/
theorem chi_norm_sq_eq_marginalDensity {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hb : ℝ) (S : Q → ℝ) (Ψ : Q → E) (q : Q) :
    ‖EXF.chi hb S Ψ q‖ ^ 2 = EXF.marginalDensity (Ψ q) :=
  EXF.nuclearAmplitude_marginal hb (S q) (Ψ q)

/-- Squared norm of the gauged EXF nuclear amplitude equals the same marginal
    density, via the marginal component of `EXF.gauge_invariance`. -/
theorem gaugedChi_norm_sq_eq_marginalDensity {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hb : ℝ) (hhb : hb ≠ 0) (θ S : Q → ℝ)
    (Ψ : Q → E) (hΨ : ∀ q, Ψ q ≠ 0) (q : Q) :
    ‖gaugedChi hb θ S Ψ q‖ ^ 2 = EXF.marginalDensity (Ψ q) :=
  (EXF.gauge_invariance hb hhb Ψ hΨ S θ).2.2 q

/-- The marginal potential built from the reference amplitude field is
    `f ∘ marginalDensity`. -/
theorem marginalPotential_ampField {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → ℝ) (hb : ℝ) (S : Q → ℝ) (Ψ : Q → E) :
    marginalPotential f (ampField hb S Ψ) =
      fun q => f (EXF.marginalDensity (Ψ q)) := by
  funext q
  exact congrArg f (chi_norm_sq_eq_marginalDensity hb S Ψ q)

/-- The marginal potential built from the gauged amplitude field is the same
    function `f ∘ marginalDensity`, independently of the gauge `θ`. -/
theorem marginalPotential_gaugedChi {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → ℝ) (hb : ℝ) (hhb : hb ≠ 0) (θ S : Q → ℝ)
    (Ψ : Q → E) (hΨ : ∀ q, Ψ q ≠ 0) :
    marginalPotential f (gaugedChi hb θ S Ψ) =
      fun q => f (EXF.marginalDensity (Ψ q)) := by
  funext q
  exact congrArg f (gaugedChi_norm_sq_eq_marginalDensity hb hhb θ S Ψ hΨ q)

/-- **Bridge premise B1 is discharged (without new hypotheses) for potentials
    defined directly from the EXF amplitude field.** -/
theorem bridgePremise_marginalPotential {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f_sol f_agg : ℝ → ℝ) (hb : ℝ) (S : Q → ℝ) (Ψ : Q → E) :
    bridgePremise (marginalPotential f_sol (ampField hb S Ψ))
      (marginalPotential f_agg (ampField hb S Ψ)) f_sol f_agg Ψ := by
  constructor
  · intro q
    exact congrFun (marginalPotential_ampField f_sol hb S Ψ) q
  · intro q
    exact congrFun (marginalPotential_ampField f_agg hb S Ψ) q

/-- Under bridge premise B1, both potentials coincide with `f ∘ marginalDensity`
    and hence with `marginalPotential` applied to the reference amplitude. -/
theorem marginalPotential_eq_left_of_bridge {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (U_sol U_agg : ChemLean.AIES.Potential Q) (f_sol f_agg : ℝ → ℝ)
    (hb : ℝ) (S : Q → ℝ) (Ψ : Q → E)
    (hBridge : bridgePremise U_sol U_agg f_sol f_agg Ψ) :
    marginalPotential f_sol (ampField hb S Ψ) = U_sol ∧
      marginalPotential f_agg (ampField hb S Ψ) = U_agg := by
  constructor
  · rw [marginalPotential_ampField]
    exact (funext hBridge.1).symm
  · rw [marginalPotential_ampField]
    exact (funext hBridge.2).symm

/-- Under bridge premise B1, `marginalPotential` built from the gauged amplitude
    field also equals `U_sol`, `U_agg` for every phase field `S'` and gauge `θ'`. -/
theorem marginalPotential_gauged_eq_of_bridge {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (U_sol U_agg : ChemLean.AIES.Potential Q)
    (f_sol f_agg : ℝ → ℝ) (hb : ℝ) (hhb : hb ≠ 0) (S' θ' : Q → ℝ)
    (Ψ : Q → E) (hΨ : ∀ q, Ψ q ≠ 0)
    (hBridge : bridgePremise U_sol U_agg f_sol f_agg Ψ) :
    marginalPotential f_sol (gaugedChi hb θ' S' Ψ) = U_sol ∧
      marginalPotential f_agg (gaugedChi hb θ' S' Ψ) = U_agg := by
  constructor
  · rw [marginalPotential_gaugedChi f_sol hb hhb θ' S' Ψ hΨ]
    exact (funext hBridge.1).symm
  · rw [marginalPotential_gaugedChi f_agg hb hhb θ' S' Ψ hΨ]
    exact (funext hBridge.2).symm

/-! ## 2. Combined EXF factorization and AIES confinement conclusions -/

/-- **Conditional composition and cross-gauge observational equivalence.**
    On the non-nodal family (`Ψ q ≠ 0`), with `hb ≠ 0`, under bridge premise B1
    (`bridgePremise`) and AIES's own hypotheses (`hU`, `hSolFinite`, `hAggFinite`
    at the cutoff `E_cut`), both factorizations (reference and gauge-transformed)
    are exact and normalized, AIES's potential order, sublevel-domain inclusion
    and barrier inequality hold, and all AIES sublevel domains and barriers
    computed from `marginalPotential` of gauged amplitudes are independent of
    the phase field `S'` and gauge `θ'`. -/
theorem result {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
    ResultStatement hb S θ Ψ F0 U_sol U_agg C F_R E_cut f_sol f_agg := by
  have hEF := EXF.exact_factorization hb hhb Ψ hΨ S
  have hGF := EXF.gauge_invariance hb hhb Ψ hΨ S θ
  have hAl := marginalPotential_eq_left_of_bridge U_sol U_agg f_sol f_agg hb S Ψ hBridge
  refine ⟨hEF.1, hEF.2.1, hEF.2.2, ?_, ?_, ?_, hAl.1, hAl.2, ?_, ?_,
    ChemLean.AIES.effectivePotential_sol_le_agg F0 U_sol U_agg hU,
    fun E' => ChemLean.AIES.accessible_agg_subset_sol F0 U_sol U_agg hU E',
    ChemLean.AIES.barrier_sol_le_agg F0 U_sol U_agg C E_cut F_R hU hSolFinite hAggFinite,
    ?_, ?_, ?_⟩
  · intro q
    exact (hGF.1 q)
  · intro q
    exact hGF.2.1 q
  · intro q
    exact hGF.2.2 q
  · exact (marginalPotential_gauged_eq_of_bridge U_sol U_agg f_sol f_agg hb hhb S θ Ψ hΨ hBridge).1
  · exact (marginalPotential_gauged_eq_of_bridge U_sol U_agg f_sol f_agg hb hhb S θ Ψ hΨ hBridge).2
  · intro S' θ'
    exact marginalPotential_gauged_eq_of_bridge U_sol U_agg f_sol f_agg hb hhb S' θ' Ψ hΨ hBridge
  · intro S' θ' E'
    have hp := marginalPotential_gauged_eq_of_bridge U_sol U_agg f_sol f_agg hb hhb S' θ' Ψ hΨ hBridge
    rw [hp.1, hp.2]
    exact ⟨rfl, rfl⟩
  · intro S' θ' E'
    have hp := marginalPotential_gauged_eq_of_bridge U_sol U_agg f_sol f_agg hb hhb S' θ' Ψ hΨ hBridge
    rw [hp.1, hp.2]
    exact ⟨rfl, rfl⟩

/-! ## 3. Observable invariance versus pair distinguishability -/

/-- Under the specific gauge `θ(q) = π ħ` (`u = e^{iπ} = -1`), both `χ` and `Φ`
    change strictly at every non-nodal configuration, even though `Ψ`,
    `|χ|²` and all marginal-density-derived AIES observables stay unchanged.
    Uses `EXF.phase_ambiguity`. -/
theorem gauged_pair_differs_at_pi_gauge {Q E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hb : ℝ) (hhb : hb ≠ 0)
    (S : Q → ℝ) (Ψ : Q → E) (hΨ : ∀ q, Ψ q ≠ 0) (q : Q) :
    gaugedChi hb (fun _ => Real.pi * hb) S Ψ q ≠ EXF.chi hb S Ψ q ∧
      gaugedPhi hb (fun _ => Real.pi * hb) S Ψ q ≠ EXF.phi hb S Ψ q ∧
      ‖gaugedChi hb (fun _ => Real.pi * hb) S Ψ q‖ ^ 2 =
        ‖EXF.chi hb S Ψ q‖ ^ 2 := by
  have h := EXF.phase_ambiguity hb hhb (Ψ q) (hΨ q) (S q)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [gaugedChi, EXF.chi] using h.1
  · simpa only [gaugedPhi, EXF.phi, EXF.chi] using h.2.1
  · rw [gaugedChi_norm_sq_eq_marginalDensity hb hhb _ S Ψ hΨ q,
      chi_norm_sq_eq_marginalDensity hb S Ψ q]

/-- **Candidate bridge B3 (phase-sensitive potentials are gauge invariant) is
    refuted.**  Define AIES potentials from `Re(χ)` with multipliers `1` and `2`.
    In gauge `S = 0` at `Ψ ≡ 1` one has `χ = 1`, so `U_sol ≤ U_agg` reads
    `1 ≤ 2` and holds; after the EXF gauge `θ = πħ` (which leaves `Ψ` and `|χ|²`
    unchanged) `χ` becomes `-1`, so `U_sol ≤ U_agg` reads `-1 ≤ -2` and fails.
    Hence no universal gauge invariance of `hU` holds for phase-sensitive
    potentials. -/
theorem phase_potential_order_not_gauge_invariant :
    ¬ (∀ (hb : ℝ), hb ≠ 0 → ∀ (S θ : Unit → ℝ) (Ψ : Unit → ℂ),
        (∀ q : Unit, Ψ q ≠ 0) →
        (∀ q : Unit, ampRePotential 1 (ampField hb S Ψ) q ≤
          ampRePotential 2 (ampField hb S Ψ) q) →
        (∀ q : Unit, ampRePotential 1 (gaugedChi hb θ S Ψ) q ≤
          ampRePotential 2 (gaugedChi hb θ S Ψ) q)) := by
  intro h
  set hb : ℝ := EXF.hbar EXF.witnessConstants with hhb_def
  have hhb : hb ≠ 0 := EXF.hbar_ne_zero EXF.witnessConstants
  have hΨ : ∀ _ : Unit, (1 : ℂ) ≠ 0 := fun _ => by norm_num
  have hχref : ampField hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = 1 := by
    simpa only [ampField, EXF.chi] using EXF.witness_phase_values.2.1
  have hχg : gaugedChi hb (fun _ : Unit => Real.pi * hb)
      (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = -1 := by
    show EXF.phaseFactor hb (-(Real.pi * hb)) *
      EXF.chi hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = -1
    rw [show EXF.chi hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = 1 from hχref,
      mul_one, EXF.phaseFactor_neg_pi_mul hb hhb]
  have hBefore : ∀ q : Unit,
      ampRePotential 1 (ampField hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ))) q ≤
      ampRePotential 2 (ampField hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ))) q := by
    intro q
    cases q
    simp only [ampRePotential, hχref, Complex.one_re]
    norm_num
  have hAfter := h hb hhb (fun _ : Unit => (0 : ℝ))
    (fun _ : Unit => Real.pi * hb) (fun _ => (1 : ℂ)) hΨ hBefore () 
  simp only [ampRePotential, hχg, Complex.neg_re, Complex.one_re] at hAfter
  norm_num at hAfter

/-- Concrete companion of the B3 refutation: the real-part potential order
    holds before the `πħ` gauge and fails after it, and the AIES sublevel domain
    `D_sol(0)` of that phase-sensitive potential changes membership at `()`. -/
theorem phase_potential_domain_and_order_change :
    (∀ q : Unit,
      ampRePotential 1 (ampField (EXF.hbar EXF.witnessConstants) (fun _ => 0)
        (fun _ => (1 : ℂ))) q ≤
      ampRePotential 2 (ampField (EXF.hbar EXF.witnessConstants) (fun _ => 0)
        (fun _ => (1 : ℂ))) q) ∧
    (¬ (∀ q : Unit,
      ampRePotential 1 (gaugedChi (EXF.hbar EXF.witnessConstants)
        (fun _ => Real.pi * EXF.hbar EXF.witnessConstants) (fun _ => 0)
        (fun _ => (1 : ℂ))) q ≤
      ampRePotential 2 (gaugedChi (EXF.hbar EXF.witnessConstants)
        (fun _ => Real.pi * EXF.hbar EXF.witnessConstants) (fun _ => 0)
        (fun _ => (1 : ℂ))) q)) ∧
    (() ∉ ChemLean.AIES.accessibleDomain
      (fun _ : Unit => (0 : ℝ))
      (ampRePotential 1 (ampField (EXF.hbar EXF.witnessConstants) (fun _ => 0)
        (fun _ => (1 : ℂ)))) 0) ∧
    (() ∈ ChemLean.AIES.accessibleDomain
      (fun _ : Unit => (0 : ℝ))
      (ampRePotential 1 (gaugedChi (EXF.hbar EXF.witnessConstants)
        (fun _ => Real.pi * EXF.hbar EXF.witnessConstants) (fun _ => 0)
        (fun _ => (1 : ℂ)))) 0) := by
  set hb : ℝ := EXF.hbar EXF.witnessConstants with hhb_def
  have hhb : hb ≠ 0 := EXF.hbar_ne_zero EXF.witnessConstants
  have hχref : ampField hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = 1 := by
    simpa only [ampField, EXF.chi] using EXF.witness_phase_values.2.1
  have hχg : gaugedChi hb (fun _ : Unit => Real.pi * hb)
      (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = -1 := by
    show EXF.phaseFactor hb (-(Real.pi * hb)) *
      EXF.chi hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = -1
    rw [show EXF.chi hb (fun _ : Unit => (0 : ℝ)) (fun _ => (1 : ℂ)) () = 1 from hχref,
      mul_one, EXF.phaseFactor_neg_pi_mul hb hhb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    cases q
    simp only [ampRePotential, hχref, Complex.one_re]
    norm_num
  · intro h
    have h' := h ()
    simp only [ampRePotential, hχg, Complex.neg_re, Complex.one_re] at h'
    norm_num at h'
  · intro hmem
    simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      ChemLean.AIES.effectivePotential, Set.mem_ofPred_eq] at hmem
    simp only [ampRePotential, hχref, Complex.one_re] at hmem
    norm_num at hmem
  · simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      ChemLean.AIES.effectivePotential, Set.mem_ofPred_eq]
    simp only [ampRePotential, hχg, Complex.neg_re, Complex.one_re]
    norm_num

/-! ## 4. Accessible domains versus non-nodal support (bridge B4, excluded) -/

/-- Explicit potentials on `ℝ` for the domain/support separation model:
    `F0(q) = q²`, `U_sol = U_agg = 0`, cutoff `E = 1`, so `D_sol(1) = D_agg(1)`
    is the interval `[-1, 1]` and `hU` holds trivially. -/
def harmF0 : ChemLean.AIES.Potential ℝ := fun q => q ^ 2
def harmUsol : ChemLean.AIES.Potential ℝ := fun _ => 0
def harmUagg : ChemLean.AIES.Potential ℝ := fun _ => 0

/-- Nodal wavefunction family `Ψ_node(q) = q` in `E = ℂ`: node at `q = 0`,
    which lies inside the accessible domain `D(1)`. -/
def nodeFamily : ℝ → ℂ := fun q => (q : ℂ)

/-- Nodeless wavefunction family `Ψ_const(q) = 1` in `E = ℂ`: nonzero at `q = 2`,
    which lies outside the accessible domain `D(1)`. -/
def constFamily : ℝ → ℂ := fun _ => (1 : ℂ)

/-- At an accessible configuration that is a nodal point (`q = 0 ∈ D(1)`),
    the marginal density vanishes and no normalized conditional amplitude
    exists: `‖Φ‖ = 0 ≠ 1` and `exists_normalized_factorization_iff` fails.
    Uses `EXF.marginalDensity_eq_zero_iff`, `EXF.nodal_obstruction` and
    `EXF.exists_normalized_factorization_iff`. -/
theorem accessible_node_has_no_normalized_factorization (hb : ℝ) (hhb : hb ≠ 0)
    (S : ℝ → ℝ) :
    (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain harmF0 harmUagg 1 ∧
    (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain harmF0 harmUsol 1 ∧
    EXF.marginalDensity (nodeFamily 0) = 0 ∧
    ‖EXF.phi hb S nodeFamily 0‖ ≠ 1 ∧
    ¬ (∃ χ : ℂ, ∃ Φ : ℂ, χ ≠ 0 ∧ nodeFamily 0 = χ • Φ ∧ ‖Φ‖ = 1) := by
  have hΨ0 : nodeFamily 0 = 0 := by simp [nodeFamily]
  have hmd : EXF.marginalDensity (nodeFamily 0) = 0 :=
    (EXF.marginalDensity_eq_zero_iff (nodeFamily 0)).2 hΨ0
  have hnorm0 : ‖EXF.phi hb S nodeFamily 0‖ = 0 := by
    have h := (EXF.nodal_obstruction (E := ℂ) (EXF.chi hb S nodeFamily 0)).2
    simpa only [EXF.phi, hΨ0] using h
  refine ⟨?_, ?_, hmd, ?_, ?_⟩
  · norm_num [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      ChemLean.AIES.effectivePotential, harmF0, harmUagg]
  · norm_num [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      ChemLean.AIES.effectivePotential, harmF0, harmUsol]
  · rw [hnorm0]
    norm_num
  · intro hex
    have hiff := (EXF.exists_normalized_factorization_iff hb hhb (nodeFamily 0)).mp hex
    exact hiff hmd

/-- At a non-nodal configuration outside the accessible domain (`q = 2 ∉ D(1)`
    for `F = q²`), exact factorization still holds: `χ ≠ 0`, `Ψ = χ • Φ` and
    `‖Φ‖ = 1`.  Uses `EXF.nuclearAmplitude_ne_zero` and `EXF.exact_factorization_at`. -/
theorem nonnodal_outside_accessible_domain (hb : ℝ) (hhb : hb ≠ 0)
    (S : ℝ → ℝ) :
    (2 : ℝ) ∉ ChemLean.AIES.accessibleDomain harmF0 harmUagg 1 ∧
    (2 : ℝ) ∉ ChemLean.AIES.accessibleDomain harmF0 harmUsol 1 ∧
    EXF.chi hb S constFamily 2 ≠ 0 ∧
    constFamily 2 = EXF.chi hb S constFamily 2 • EXF.phi hb S constFamily 2 ∧
    ‖EXF.phi hb S constFamily 2‖ = 1 ∧
    EXF.marginalDensity (constFamily 2) ≠ 0 := by
  have hΨ2 : constFamily 2 ≠ 0 := by norm_num [constFamily]
  have hEF := EXF.exact_factorization_at hb hhb (constFamily 2) hΨ2 (S 2)
  have hχne : EXF.chi hb S constFamily 2 ≠ 0 :=
    EXF.nuclearAmplitude_ne_zero hb (S 2) (constFamily 2) hΨ2
  refine ⟨?_, ?_, hχne, ?_, ?_, ?_⟩
  · norm_num [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      ChemLean.AIES.effectivePotential, harmF0, harmUagg]
  · norm_num [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
      ChemLean.AIES.effectivePotential, harmF0, harmUsol]
  · simpa only [EXF.chi, EXF.phi] using hEF.1
  · simpa only [EXF.chi, EXF.phi] using hEF.2.1
  · intro hm
    exact hΨ2 ((EXF.marginalDensity_eq_zero_iff (constFamily 2)).mp hm)

/-- Universal statement of B4 is refuted: sublevel-domain inclusion does not
    imply non-nodal-domain inclusion in either direction. -/
theorem domain_inclusion_does_not_imply_nonnodal_inclusion (hb : ℝ) (hhb : hb ≠ 0)
    (S : ℝ → ℝ) :
    ChemLean.AIES.accessibleDomain harmF0 harmUagg 1 ⊆
        ChemLean.AIES.accessibleDomain harmF0 harmUsol 1 ∧
      ¬ ((∀ q : ℝ, q ∈ ChemLean.AIES.accessibleDomain harmF0 harmUagg 1 →
            ‖EXF.phi hb S nodeFamily q‖ = 1)) ∧
      ¬ ((∀ q : ℝ, q ∈ ChemLean.AIES.accessibleDomain harmF0 harmUsol 1 →
            ‖EXF.phi hb S nodeFamily q‖ = 1)) ∧
      ¬ ((∀ q : ℝ, EXF.marginalDensity (constFamily q) ≠ 0 →
            q ∈ ChemLean.AIES.accessibleDomain harmF0 harmUsol 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    exact hq
  · intro h
    exact (accessible_node_has_no_normalized_factorization hb hhb S).2.2.2.1
      (h 0 (accessible_node_has_no_normalized_factorization hb hhb S).1)
  · intro h
    exact (accessible_node_has_no_normalized_factorization hb hhb S).2.2.2.1
      (h 0 (accessible_node_has_no_normalized_factorization hb hhb S).2.1)
  · intro h
    have h2 := h 2 (nonnodal_outside_accessible_domain hb hhb S).2.2.2.2.2
    exact (nonnodal_outside_accessible_domain hb hhb S).2.1 h2

/-! ## 5. Strict barrier increase and model/result equivalence (bridge B5, excluded) -/

/-- Even when EXF exact factorization holds at every nuclear configuration and
    AIES sublevel inclusion is strict (`2 ∈ D_sol(1)` but `2 ∉ D_agg(1)`), AIES's
    own witness model has equal barriers `B_sol(1) = B_agg(1) = 0`.  Strict
    barrier increase is therefore not a consequence of either side's
    hypotheses, nor does the marginal density determine the barrier. -/
theorem strict_barrier_increase_not_forced (hb : ℝ) (hhb : hb ≠ 0)
    (S : ℝ → ℝ) :
    (∀ q : ℝ, (1 : ℂ) = EXF.chi hb S constFamily q • EXF.phi hb S constFamily q) ∧
    (∀ q : ℝ, ‖EXF.phi hb S constFamily q‖ = 1) ∧
    ChemLean.AIES.accessibleDomain ChemLean.AIES.witnessF0 ChemLean.AIES.witnessUagg
        ChemLean.AIES.witnessE ⊆
      ChemLean.AIES.accessibleDomain ChemLean.AIES.witnessF0 ChemLean.AIES.witnessUsol
        ChemLean.AIES.witnessE ∧
    (2 : ℝ) ∈ ChemLean.AIES.accessibleDomain ChemLean.AIES.witnessF0
        ChemLean.AIES.witnessUsol ChemLean.AIES.witnessE ∧
    (2 : ℝ) ∉ ChemLean.AIES.accessibleDomain ChemLean.AIES.witnessF0
        ChemLean.AIES.witnessUagg ChemLean.AIES.witnessE ∧
    ¬ (ChemLean.AIES.barrier
          (ChemLean.AIES.effectivePotential ChemLean.AIES.witnessF0
            ChemLean.AIES.witnessUsol) ChemLean.AIES.witnessFR
          (ChemLean.AIES.accessibleDomain ChemLean.AIES.witnessF0
            ChemLean.AIES.witnessUsol ChemLean.AIES.witnessE)
          ChemLean.AIES.witnessC <
        ChemLean.AIES.barrier
          (ChemLean.AIES.effectivePotential ChemLean.AIES.witnessF0
            ChemLean.AIES.witnessUagg) ChemLean.AIES.witnessFR
          (ChemLean.AIES.accessibleDomain ChemLean.AIES.witnessF0
            ChemLean.AIES.witnessUagg ChemLean.AIES.witnessE)
          ChemLean.AIES.witnessC) := by
  have hΨ : ∀ q : ℝ, constFamily q ≠ 0 := by
    intro q
    norm_num [constFamily]
  have hEF := EXF.exact_factorization hb hhb constFamily hΨ S
  have hU : ∀ q : ℝ, ChemLean.AIES.witnessUsol q ≤ ChemLean.AIES.witnessUagg q := by
    intro q
    simpa [ChemLean.AIES.witnessUsol, ChemLean.AIES.witnessUagg] using sq_nonneg q
  have hsub := ChemLean.AIES.accessible_agg_subset_sol
    ChemLean.AIES.witnessF0 ChemLean.AIES.witnessUsol ChemLean.AIES.witnessUagg hU
    ChemLean.AIES.witnessE
  have hstrict := ChemLean.AIES.witness_domain_strict
  have hEq := ChemLean.AIES.witness_barriers_equal
  refine ⟨?_, hEF.2.1, hsub, hstrict.1, hstrict.2, ?_⟩
  · intro q
    exact hEF.1 q
  · rw [hEq.1, hEq.2]
    exact lt_irrefl 0

end

end ChemRelation
