/-
  Public statements for the conditional composition between TH-000235
  (Conical-Intersection Seam Accessibility in a Compact Confined Domain) and
  TH-000252 (Aggregation Structure to Accessible-Configuration Confinement).

  `ChemRelation.Result` composes the right-hand domain inclusion and barrier
  monotonicity with the left-hand seam-accessibility dichotomy, positive-gap
  theorem, zero-gap accessibility and path exclusion.  The bridge hypotheses
  `DomainIdentification` and `FunnelIdentification` are explicit.

  `ChemRelation.witnessPositive` and `ChemRelation.witnessAccessible` are
  concrete nonempty witnesses for the two complementary regimes: seam avoidance
  (uniform positive gap, both barriers `+∞`) and finite aggregate barrier (a
  zero-gap point on the seam, both barriers finite).

  主声明记录左右两侧在显式域/漏斗识别桥下的条件组合；两个具体见证分别实现缝规避
  （一致正能隙、两侧势垒为 `+∞`）与有限聚集势垒（缝上零能隙点）两个互补 regime。
-/

import Proofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ChemRelation

open ChemLean.AIES

noncomputable section

variable {Q : Type*} [TopologicalSpace Q]

/-- **Main relation declaration.** Under the explicit bridge identifications
`D = accessibleDomain F0 U_sol E` and `C = seam a b d`, and with the left-hand
topology/continuity/compactness data, the two interfaces compose as follows:

1. the right-hand domain inclusion yields `D_agg(E) ⊆ D`;
2. the left-hand seam-accessibility dichotomy holds on `D` (uniform positive
   gap or an accessible zero-gap point);
3. the right-hand barrier monotonicity holds under both finite-barrier
   hypotheses;
4. a finite aggregate barrier forces a zero-gap point in the aggregate domain;
5. if `D` avoids the funnel `C`, then the positive gap is uniform on `D`, no
   continuous path in the aggregate domain reaches `C`, and both extended
   barriers are `⊤` (the right-hand `+∞` convention);
6. seam avoidance is incompatible with either side's finite-barrier condition.

This is a conditional composition in the shared bridge model class, not an
equivalence or implication between the two full theories. -/
theorem Result
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (F0 U_sol U_agg : Potential Q) (hU : ∀ q, U_sol q ≤ U_agg q)
    (E F_R : ℝ) (C D : Set Q)
    (hD : DomainIdentification D F0 U_sol E)
    (hC : FunnelIdentification C a b d)
    (hcompact : IsCompact D) :
    (ChemLean.AIES.accessibleDomain F0 U_agg E ⊆ D) ∧
    ((∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q) ∨
      (∃ q ∈ D, CISEAM.gap a b d q = 0)) ∧
    (ChemLean.AIES.BarrierFinite (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C →
      ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C →
      barrier (effectivePotential F0 U_sol) F_R
          (accessibleDomain F0 U_sol E) C ≤
        barrier (effectivePotential F0 U_agg) F_R
          (accessibleDomain F0 U_agg E) C) ∧
    (ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C →
      ∃ q ∈ accessibleDomain F0 U_agg E, CISEAM.gap a b d q = 0) ∧
    (D ∩ C = ∅ →
      (∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q) ∧
      (∀ γ : CISEAM.ConfinedPath (accessibleDomain F0 U_agg E),
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ C) ∧
      barrier (effectivePotential F0 U_sol) F_R
          (accessibleDomain F0 U_sol E) C = ⊤ ∧
      barrier (effectivePotential F0 U_agg) F_R
          (accessibleDomain F0 U_agg E) C = ⊤) := by
  have hsub : accessibleDomain F0 U_agg E ⊆ D :=
    agg_subset_domain F0 U_sol U_agg hU E D hD
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · exact gap_dichotomy_on_domain a b d ha hb hd hcompact
  · intro hSolFinite hAggFinite
    exact barrier_monotone F0 U_sol U_agg C E F_R hU hSolFinite hAggFinite
  · intro hAggFinite
    exact finiteAggBarrier_gives_zeroGap a b d F0 U_sol U_agg C E F_R hC hAggFinite
  · intro hdisj
    have htop := seamAvoidance_barrier_top a b d F0 U_sol U_agg C D E F_R hU hD hdisj
    refine ⟨?_, ?_, htop.1, htop.2⟩
    · exact seamAvoidance_positiveGap a b d ha hb hd C D hC hcompact hdisj
    · exact seamAvoidance_noPath a b d C D (accessibleDomain F0 U_agg E) hC hsub hdisj

/-- Seam avoidance is incompatible with the finite-barrier hypothesis used by
the right-hand primary theorem; this is the formal premise-dependency boundary
between the two regimes. -/
theorem seamAvoidance_not_barrierFinite_result
    (a b d : Q → ℝ) (F0 U_sol U_agg : Potential Q)
    (E F_R : ℝ) (C D : Set Q)
    (hU : ∀ q, U_sol q ≤ U_agg q) (hD : DomainIdentification D F0 U_sol E)
    (hdisj : D ∩ C = ∅) :
    ¬ ChemLean.AIES.BarrierFinite (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C ∧
      ¬ ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C :=
  seamAvoidance_not_barrierFinite a b d F0 U_sol U_agg C D E F_R hU hD hdisj

/-- The bridge-relative seam-disjointness criterion on the left domain. -/
theorem seamAvoidance_iff_positive_result
    (a b d : Q → ℝ) (C D : Set Q) (hC : FunnelIdentification C a b d) :
    D ∩ C = ∅ ↔ ∀ q ∈ D, 0 < CISEAM.gap a b d q :=
  seamAvoidance_iff_positive a b d C D hC

/-! ## Concrete witnesses -/

/-- Reference free-energy function of the positive-gap and accessible witnesses. -/
def witnessF0 : ℝ → ℝ := fun q => q ^ 2

/-- Solution environment potential of the witnesses. -/
def witnessUsol : ℝ → ℝ := fun _ => 0

/-- Aggregate environment potential of the positive-gap witness. -/
def witnessUaggPos : ℝ → ℝ := fun _ => 0

/-- Aggregate environment potential of the accessible witness. -/
def witnessUaggAcc : ℝ → ℝ := fun q => q ^ 2

/-- Energy cutoff of the witnesses. -/
def witnessE : ℝ := 1

/-- Common reactant reference of the witnesses. -/
def witnessFR : ℝ := 0

/-- The solution accessible domain of the witnesses is the compact interval
`[-1,1]`. -/
theorem witnessDomain_eq_Icc :
    ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE =
      Set.Icc (-1 : ℝ) 1 := by
  ext q
  simp only [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    ChemLean.AIES.effectivePotential, witnessF0, witnessUsol, witnessE,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg q, sq_nonneg (q - 1), sq_nonneg (q + 1)]
  · intro h
    nlinarith [sq_nonneg q, h.1, h.2]

/-- The witness domain is compact. -/
theorem witnessDomain_isCompact :
    IsCompact (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) := by
  rw [witnessDomain_eq_Icc]
  exact isCompact_Icc

/-- Continuity of the left positive-gap witness coefficients. -/
theorem witnessContinuousA : Continuous CISEAM.witnessA := by
  change Continuous (fun _ : ℝ => (1 : ℝ))
  exact continuous_const

theorem witnessContinuousB : Continuous CISEAM.witnessB := by
  change Continuous (fun _ : ℝ => (1 : ℝ))
  exact continuous_const

theorem witnessContinuousD : Continuous CISEAM.witnessD := by
  change Continuous (fun _ : ℝ => (0 : ℝ))
  exact continuous_const

/-- Nonempty concrete witness for the seam-avoidance regime: on `Q = ℝ` the left
positive-gap coefficients `(1,1,0)` have empty seam, the right solution domain
at cutoff `1` is the compact interval `[-1,1]`, the potentials are ordered, the
left gap is uniformly at least `1`, and the right extended barriers are `⊤`. -/
theorem witnessPositive :
    DomainIdentification
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
        witnessF0 witnessUsol witnessE ∧
      FunnelIdentification (∅ : Set ℝ)
        CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD ∧
      IsCompact (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) ∧
      (∀ q, witnessUaggPos q ≥ witnessUsol q) ∧
      (∃ ε > 0, ∀ q ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE,
        ε ≤ CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD q) ∧
      ChemLean.AIES.barrier (effectivePotential witnessF0 witnessUsol) witnessFR
          (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
          (CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD) = ⊤ := by
  have hD : DomainIdentification
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
      witnessF0 witnessUsol witnessE := rfl
  have hC : FunnelIdentification (∅ : Set ℝ)
      CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD := by
    show (∅ : Set ℝ) = CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD
    rw [CISEAM.witness_seam_eq_empty]
  refine ⟨hD, hC, witnessDomain_isCompact, ?_, ?_, ?_⟩
  · intro q
    simp [witnessUaggPos, witnessUsol]
  · exact ⟨1, by norm_num, fun q _ => CISEAM.witness_gap_ge_one q⟩
  · have hdisj : ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE ∩
        CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD = ∅ := by
      rw [CISEAM.witness_seam_eq_empty]
      exact Set.inter_empty _
    exact ChemLean.AIES.barrier_of_empty (effectivePotential witnessF0 witnessUsol) witnessFR
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
      (CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD) hdisj

/-- Functional values of the positive-gap witness: the gap is `sqrt 5` and at
`q = 0` it is strictly positive. -/
theorem witnessPositive_gap :
    CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD 0 = Real.sqrt 5 ∧
      1 < CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD 0 := by
  constructor
  · exact CISEAM.witness_gap 0
  · rw [CISEAM.witness_gap 0]
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact this

/-- Continuity of the left accessible-witness coefficients. -/
theorem witnessCrossContinuousA : Continuous CISEAM.witnessCrossA := by
  change Continuous (fun x : ℝ => x)
  exact continuous_id

theorem witnessCrossContinuousB : Continuous CISEAM.witnessCrossB := by
  change Continuous (fun x : ℝ => x)
  exact continuous_id

theorem witnessCrossContinuousD : Continuous CISEAM.witnessCrossD := by
  change Continuous (fun _ : ℝ => (0 : ℝ))
  exact continuous_const

/-- The aggregate accessible domain of the accessible witness contains `0`. -/
theorem witnessAccessible_zero_mem_agg :
    (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE := by
  simp [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    ChemLean.AIES.effectivePotential, witnessF0, witnessUaggAcc, witnessE]

/-- The solution accessible domain of the accessible witness contains `0`. -/
theorem witnessAccessible_zero_mem_sol :
    (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE := by
  simp [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
    ChemLean.AIES.effectivePotential, witnessF0, witnessUsol, witnessE]

/-- Nonempty concrete witness for the finite-barrier/accessible-seam regime:
the left crossing coefficients `(q, q, 0)` have seam `{0}`, the solution domain
is the compact interval `[-1,1]`, the aggregate domain contains `0`, the gap
vanishes at `0`, and both right-hand finite-barrier conditions hold. -/
theorem witnessAccessible :
    DomainIdentification
        (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
        witnessF0 witnessUsol witnessE ∧
      FunnelIdentification ({0} : Set ℝ)
        CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD ∧
      IsCompact (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) ∧
      (∀ q, witnessUaggAcc q ≥ witnessUsol q) ∧
      (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE ∧
      CISEAM.gap CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD 0 = 0 ∧
      ChemLean.AIES.BarrierFinite (effectivePotential witnessF0 witnessUsol) witnessFR
          (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) ({0} : Set ℝ) ∧
      ChemLean.AIES.BarrierFinite (effectivePotential witnessF0 witnessUaggAcc) witnessFR
          (ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE) ({0} : Set ℝ) := by
  have hD : DomainIdentification
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
      witnessF0 witnessUsol witnessE := rfl
  have hC : FunnelIdentification ({0} : Set ℝ)
      CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD := by
    show ({0} : Set ℝ) = CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB
      CISEAM.witnessCrossD
    rw [CISEAM.witnessCross_seam_eq_singleton]
  refine ⟨hD, hC, witnessDomain_isCompact, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change (0 : ℝ) ≤ q ^ 2
    exact sq_nonneg q
  · exact witnessAccessible_zero_mem_agg
  · exact CISEAM.witnessCross_gap_zero
  · constructor
    · refine ⟨0, ?_, ?_⟩
      · exact witnessAccessible_zero_mem_sol
      · exact Set.mem_singleton (0 : ℝ)
    · refine ⟨0, ?_⟩
      rintro y ⟨q, hq, rfl⟩
      have hq0 : q = 0 := by simpa using hq.2
      subst q
      simp [ChemLean.AIES.effectivePotential, witnessF0, witnessUsol, witnessFR]
  · constructor
    · refine ⟨0, ?_, ?_⟩
      · exact witnessAccessible_zero_mem_agg
      · exact Set.mem_singleton (0 : ℝ)
    · refine ⟨0, ?_⟩
      rintro y ⟨q, hq, rfl⟩
      have hq0 : q = 0 := by simpa using hq.2
      subst q
      simp [ChemLean.AIES.effectivePotential, witnessF0, witnessUaggAcc, witnessFR]

/-- Concrete instance of the main relation in the finite-barrier regime.  It
applies `ChemRelation.Result` to the accessible witness and records the
resulting accessible zero-gap point and barrier comparison. -/
theorem witnessAccessible_result :
    (ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE ⊆
        ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) ∧
      (∃ q ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE,
        CISEAM.gap CISEAM.witnessCrossA CISEAM.witnessCrossB
          CISEAM.witnessCrossD q = 0) ∧
      ChemLean.AIES.barrier (effectivePotential witnessF0 witnessUsol) witnessFR
          (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) ({0} : Set ℝ) ≤
        ChemLean.AIES.barrier (effectivePotential witnessF0 witnessUaggAcc) witnessFR
          (ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE) ({0} : Set ℝ) := by
  have hD : DomainIdentification
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE)
      witnessF0 witnessUsol witnessE := rfl
  have hC : FunnelIdentification ({0} : Set ℝ)
      CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD := by
    show ({0} : Set ℝ) = CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB
      CISEAM.witnessCrossD
    rw [CISEAM.witnessCross_seam_eq_singleton]
  have hU : ∀ q, witnessUsol q ≤ witnessUaggAcc q := by
    intro q
    change (0 : ℝ) ≤ q ^ 2
    exact sq_nonneg q
  have hFiniteSol : ChemLean.AIES.BarrierFinite
      (effectivePotential witnessF0 witnessUsol) witnessFR
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) ({0} : Set ℝ) := by
    constructor
    · refine ⟨0, ?_, ?_⟩
      · exact witnessAccessible_zero_mem_sol
      · exact Set.mem_singleton (0 : ℝ)
    · refine ⟨0, ?_⟩
      rintro y ⟨q, hq, rfl⟩
      have hq0 : q = 0 := by simpa using hq.2
      subst q
      simp [ChemLean.AIES.effectivePotential, witnessF0, witnessUsol, witnessFR]
  have hFiniteAgg : ChemLean.AIES.BarrierFinite
      (effectivePotential witnessF0 witnessUaggAcc) witnessFR
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUaggAcc witnessE) ({0} : Set ℝ) := by
    constructor
    · refine ⟨0, ?_, ?_⟩
      · exact witnessAccessible_zero_mem_agg
      · exact Set.mem_singleton (0 : ℝ)
    · refine ⟨0, ?_⟩
      rintro y ⟨q, hq, rfl⟩
      have hq0 : q = 0 := by simpa using hq.2
      subst q
      simp [ChemLean.AIES.effectivePotential, witnessF0, witnessUaggAcc, witnessFR]
  have hres := Result CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD
    witnessCrossContinuousA witnessCrossContinuousB witnessCrossContinuousD
    witnessF0 witnessUsol witnessUaggAcc hU witnessE witnessFR ({0} : Set ℝ)
    (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) hD hC
    witnessDomain_isCompact
  refine ⟨hres.1, hres.2.2.2.1 hFiniteAgg, ?_⟩
  exact hres.2.2.1 hFiniteSol hFiniteAgg

/-- Bridge B4 is essential: without identifying the right-hand funnel with the
left-hand seam, a compact domain can avoid the seam with a uniform positive gap
while both right-hand finite-barrier conditions still hold for a different
funnel `{0}`. -/
theorem funnelIdentification_needed :
    ∃ (a b d : ℝ → ℝ) (F0 U_sol U_agg : ℝ → ℝ) (E F_R : ℝ) (C D : Set ℝ),
      DomainIdentification D F0 U_sol E ∧
      IsCompact D ∧
      (D ∩ CISEAM.seam a b d = ∅) ∧
      C ≠ CISEAM.seam a b d ∧
      (∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q) ∧
      ChemLean.AIES.BarrierFinite (effectivePotential F0 U_sol) F_R
        (ChemLean.AIES.accessibleDomain F0 U_sol E) C ∧
      ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
        (ChemLean.AIES.accessibleDomain F0 U_agg E) C := by
  refine ⟨CISEAM.witnessA, CISEAM.witnessB, CISEAM.witnessD,
    witnessF0, witnessUsol, witnessUaggPos, witnessE, witnessFR, ({0} : Set ℝ),
    ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact witnessDomain_isCompact
  · rw [CISEAM.witness_seam_eq_empty]
    exact Set.inter_empty _
  · rw [CISEAM.witness_seam_eq_empty]
    intro h
    have hmem : (0 : ℝ) ∈ ({0} : Set ℝ) := Set.mem_singleton 0
    rw [h] at hmem
    exact (Set.notMem_empty (0 : ℝ)) hmem
  · exact ⟨1, by norm_num, fun q _ => CISEAM.witness_gap_ge_one q⟩
  · have h0 : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE :=
      witnessAccessible_zero_mem_sol
    have hval : effectivePotential witnessF0 witnessUsol 0 - witnessFR = 0 := by
      simp [ChemLean.AIES.effectivePotential, witnessF0, witnessUsol, witnessFR]
    exact barrierFinite_singleton (effectivePotential witnessF0 witnessUsol) witnessFR
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUsol witnessE) 0 h0 hval
  · have h0 : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain witnessF0 witnessUaggPos witnessE := by
      simp [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
        ChemLean.AIES.effectivePotential, witnessF0, witnessUaggPos, witnessE]
    have hval : effectivePotential witnessF0 witnessUaggPos 0 - witnessFR = 0 := by
      simp [ChemLean.AIES.effectivePotential, witnessF0, witnessUaggPos, witnessFR]
    exact barrierFinite_singleton (effectivePotential witnessF0 witnessUaggPos) witnessFR
      (ChemLean.AIES.accessibleDomain witnessF0 witnessUaggPos witnessE) 0 h0 hval

/-- Bridge B3 is essential: without identifying the left-hand compact domain
with the right-hand solution accessible domain, the left-hand positive-gap
regime and both right-hand finite-barrier conditions coexist (the right domain
is all of `ℝ`, while the left domain is the compact singleton `{1}`). -/
theorem domainIdentification_needed :
    ∃ (a b d : ℝ → ℝ) (F0 U_sol U_agg : ℝ → ℝ) (E F_R : ℝ) (C D : Set ℝ),
      (C = CISEAM.seam a b d) ∧
      (D ∩ CISEAM.seam a b d = ∅) ∧
      IsCompact D ∧
      (∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q) ∧
      ¬ DomainIdentification D F0 U_sol E ∧
      ChemLean.AIES.BarrierFinite (effectivePotential F0 U_sol) F_R
        (ChemLean.AIES.accessibleDomain F0 U_sol E) C ∧
      ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
        (ChemLean.AIES.accessibleDomain F0 U_agg E) C := by
  refine ⟨CISEAM.witnessCrossA, CISEAM.witnessCrossB, CISEAM.witnessCrossD,
    (fun _ : ℝ => (0 : ℝ)), (fun _ : ℝ => (0 : ℝ)), (fun _ : ℝ => (0 : ℝ)),
    0, 0, ({0} : Set ℝ), ({1} : Set ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CISEAM.witnessCross_seam_eq_singleton.symm
  · rw [CISEAM.witnessCross_seam_eq_singleton]
    ext q
    simp
  · exact isCompact_singleton
  · have hdisj : ({1} : Set ℝ) ∩
        CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB
          CISEAM.witnessCrossD = ∅ := by
      rw [CISEAM.witnessCross_seam_eq_singleton]
      ext q
      simp
    exact CISEAM.exists_pos_gap_of_seam_disjoint
      CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD
      witnessCrossContinuousA witnessCrossContinuousB witnessCrossContinuousD
      isCompact_singleton hdisj
  · intro h
    have h0 : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain
        (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 := by
      simp [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
        ChemLean.AIES.effectivePotential]
    rw [← h] at h0
    norm_num at h0
  · have h0 : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain
        (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 := by
      simp [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
        ChemLean.AIES.effectivePotential]
    have hval : effectivePotential (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ))
        0 - 0 = 0 := by
      simp [ChemLean.AIES.effectivePotential]
    exact barrierFinite_singleton
      (effectivePotential (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ))) 0
      (ChemLean.AIES.accessibleDomain (fun _ : ℝ => (0 : ℝ))
        (fun _ : ℝ => (0 : ℝ)) 0) 0 h0 hval
  · have h0 : (0 : ℝ) ∈ ChemLean.AIES.accessibleDomain
        (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 := by
      simp [ChemLean.AIES.accessibleDomain, ChemLean.AIES.sublevel,
        ChemLean.AIES.effectivePotential]
    have hval : effectivePotential (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ))
        0 - 0 = 0 := by
      simp [ChemLean.AIES.effectivePotential]
    exact barrierFinite_singleton
      (effectivePotential (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ))) 0
      (ChemLean.AIES.accessibleDomain (fun _ : ℝ => (0 : ℝ))
        (fun _ : ℝ => (0 : ℝ)) 0) 0 h0 hval

end

end ChemRelation
