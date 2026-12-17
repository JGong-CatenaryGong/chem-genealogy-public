import Proofs

/- Public relation statements. The proved relation is conditional composition,
   not a general identification of the two barrier quantities. -/

noncomputable section

namespace ChemRelation

/-- **Main relation.** Under the left theory's hypotheses and the explicit
    right-model energy/reference bridge, the left accessible-domain inclusion
    discharges the right model's inclusion premise. The conclusion retains the
    left barrier ordering and obtains the right theory's barrier, path, and
    rate consequences through `RIMCONF.rimconf_main`. -/
theorem Result {Q : Type*} [TopologicalSpace Q]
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
      A kB T :=
  result_core F0 U_sol U_agg C E F_R hU hSolFinite hAggFinite hBridge
    hA hkB hT

/-- Nonempty concrete instance of the main relation on the real line. -/
theorem witnessResult :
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
    RightMainConclusion witnessModel 1 1 1 :=
  witnessResult_core

/-- Non-vacuity witness: the mapped aggregate domain meets the singleton
    funnel at `q = 1`. -/
theorem witness_nonempty : (witnessModel.Dagg ∩ witnessModel.C).Nonempty :=
  witness_nonempty_core

/-- Compatibility boundary: the proved composition does not identify the left
    environment-dependent barrier with the projected right common-energy
    barrier. In this witness their aggregate values are `1` and `0`. -/
theorem exclusion_barrier_mismatch :
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential witnessF0 witnessUsol) witnessFR
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
        witnessC = 0 ∧
    ChemLean.AIES.barrier
        (ChemLean.AIES.effectivePotential witnessF0 witnessUagg) witnessFR
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUagg witnessE)
        witnessC = 1 ∧
    RIMCONF.domainBarrier witnessModel witnessModel.Dagg = 0 :=
  exclusion_barrier_mismatch_core

end ChemRelation
