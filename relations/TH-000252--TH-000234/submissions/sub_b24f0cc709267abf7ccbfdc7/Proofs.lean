import Definitions

/- Proofs of the conditional composition and its concrete non-vacuity and
   exclusion witnesses. -/

noncomputable section

namespace ChemRelation

/-- Left domain inclusion, left barrier monotonicity, and the full right main
    conclusion under the explicit common-energy/reference bridge. -/
theorem result_core {Q : Type*} [TopologicalSpace Q]
    (F0 U_sol U_agg : ChemLean.AIES.Potential Q) (C : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q)
    (hSolFinite : ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential F0 U_sol) F_R
      (ChemLean.AIES.accessibleDomain F0 U_sol E) C)
    (hAggFinite : ChemLean.AIES.BarrierFinite
      (ChemLean.AIES.effectivePotential F0 U_agg) F_R
      (ChemLean.AIES.accessibleDomain F0 U_agg E) C)
    (hBridge : bridgePremise F0 U_sol E F_R)
    {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    ChemLean.AIES.accessibleDomain F0 U_agg E ⊆
        ChemLean.AIES.accessibleDomain F0 U_sol E ∧
    ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential F0 U_sol) F_R
        (ChemLean.AIES.accessibleDomain F0 U_sol E) C ≤
      ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential F0 U_agg) F_R
        (ChemLean.AIES.accessibleDomain F0 U_agg E) C ∧
    RightMainConclusion (toRightModel F0 U_sol U_agg C E F_R hU hBridge)
      A kB T := by
  refine ⟨?_, ?_, ?_⟩
  · exact ChemLean.AIES.accessible_agg_subset_sol F0 U_sol U_agg hU E
  · exact ChemLean.AIES.barrier_sol_le_agg F0 U_sol U_agg C E F_R
      hU hSolFinite hAggFinite
  · exact RIMCONF.rimconf_main
      (toRightModel F0 U_sol U_agg C E F_R hU hBridge) hA hkB hT

/-- Concrete real-line data: the accepted left quadratic confinement witness,
    with the funnel replaced by the singleton `{1}`. -/
def witnessF0 : ChemLean.AIES.Potential ℝ := ChemLean.AIES.witnessF0

def witnessUsol : ChemLean.AIES.Potential ℝ := ChemLean.AIES.witnessUsol

def witnessUagg : ChemLean.AIES.Potential ℝ := ChemLean.AIES.witnessUagg

def witnessE : ℝ := ChemLean.AIES.witnessE

def witnessFR : ℝ := ChemLean.AIES.witnessFR

def witnessC : Set ℝ := {1}

lemma witness_hU : ∀ q, witnessUsol q ≤ witnessUagg q := by
  intro q
  simpa [witnessUsol, witnessUagg, ChemLean.AIES.witnessUsol,
    ChemLean.AIES.witnessUagg] using sq_nonneg q

lemma witness_hBridge : bridgePremise witnessF0 witnessUsol witnessE witnessFR := by
  intro q _hq
  norm_num [bridgePremise, ChemLean.AIES.effectivePotential, witnessF0,
    witnessUsol, witnessFR, ChemLean.AIES.witnessF0,
    ChemLean.AIES.witnessUsol, ChemLean.AIES.witnessFR]

lemma intersection_witnessC_of_mem {D : Set ℝ} (h1 : 1 ∈ D) :
    D ∩ witnessC = {1} := by
  ext q
  constructor
  · intro hq
    simpa [witnessC] using hq.2
  · intro hq
    have hqeq : q = 1 := by simpa [witnessC] using hq
    subst q
    exact ⟨h1, by simp [witnessC]⟩

lemma witness_sol_intersection :
    ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE ∩ witnessC =
      {1} := by
  apply intersection_witnessC_of_mem
  norm_num [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    ChemLean.AIES.effectivePotential, witnessF0, witnessUsol, witnessE,
    ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUsol,
    ChemLean.AIES.witnessE]

lemma witness_agg_intersection :
    ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE ∩ witnessC =
      {1} := by
  apply intersection_witnessC_of_mem
  norm_num [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    ChemLean.AIES.effectivePotential, witnessF0, witnessUagg, witnessE,
    ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUagg,
    ChemLean.AIES.witnessE]

lemma witness_sol_finite : ChemLean.AIES.BarrierFinite
    (ChemLean.AIES.effectivePotential witnessF0 witnessUsol) witnessFR
    (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) witnessC := by
  constructor
  · rw [witness_sol_intersection]
    simp
  · refine ⟨0, ?_⟩
    rintro y ⟨q, _hq, rfl⟩
    norm_num [ChemLean.AIES.effectivePotential, witnessF0, witnessUsol,
      witnessFR, ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUsol,
      ChemLean.AIES.witnessFR]

lemma witness_agg_finite : ChemLean.AIES.BarrierFinite
    (ChemLean.AIES.effectivePotential witnessF0 witnessUagg) witnessFR
    (ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE) witnessC := by
  constructor
  · rw [witness_agg_intersection]
    simp
  · refine ⟨0, ?_⟩
    rintro y ⟨q, _hq, rfl⟩
    simpa [ChemLean.AIES.effectivePotential, witnessF0, witnessUagg,
      witnessFR, ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUagg,
      ChemLean.AIES.witnessFR] using sq_nonneg q

/-- The concrete right model obtained by the explicit projection. -/
def witnessModel : RIMCONF.ConfinementModel ℝ :=
  toRightModel witnessF0 witnessUsol witnessUagg witnessC witnessE witnessFR
    witness_hU witness_hBridge

lemma witnessResult_core :
    ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE ⊆
        ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE ∧
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential witnessF0 witnessUsol) witnessFR
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
        witnessC ≤
      ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential witnessF0 witnessUagg) witnessFR
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE)
        witnessC ∧
    RightMainConclusion witnessModel 1 1 1 := by
  exact result_core witnessF0 witnessUsol witnessUagg witnessC witnessE
    witnessFR witness_hU witness_sol_finite witness_agg_finite witness_hBridge
    (A := 1) (kB := 1) (T := 1) (by norm_num) (by norm_num) (by norm_num)

/-- The aggregate accessible funnel intersection is visibly nonempty. -/
lemma witness_nonempty_core :
    (witnessModel.Dagg ∩ witnessModel.C).Nonempty := by
  change (ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE ∩
    witnessC).Nonempty
  rw [witness_agg_intersection]
  simp

/-- Exclusion point for result equivalence: the left aggregate barrier uses
    `F0 + U_agg` and is `1`, whereas the projected right common-energy barrier
    uses `F0 + U_sol` and is `0` on the same mapped aggregate domain. -/
lemma exclusion_barrier_mismatch_core :
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential witnessF0 witnessUsol) witnessFR
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
        witnessC = 0 ∧
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential witnessF0 witnessUagg) witnessFR
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE)
        witnessC = 1 ∧
    RIMCONF.domainBarrier witnessModel witnessModel.Dagg = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ChemLean.AIES.barrier
    rw [witness_sol_intersection]
    norm_num [ChemLean.AIES.effectivePotential, witnessF0, witnessUsol,
      witnessFR, ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUsol,
      ChemLean.AIES.witnessFR]
  · unfold ChemLean.AIES.barrier
    rw [witness_agg_intersection]
    norm_num [ChemLean.AIES.effectivePotential, witnessF0, witnessUagg,
      witnessFR, ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUagg,
      ChemLean.AIES.witnessFR]
  · change RIMCONF.barrier
      (ChemLean.AIES.effectivePotential witnessF0 witnessUsol) witnessFR
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE)
      witnessC = 0
    unfold RIMCONF.barrier
    rw [witness_agg_intersection]
    norm_num [ChemLean.AIES.effectivePotential, witnessF0, witnessUsol,
      witnessFR, ChemLean.AIES.witnessF0, ChemLean.AIES.witnessUsol,
      ChemLean.AIES.witnessFR]

end ChemRelation
