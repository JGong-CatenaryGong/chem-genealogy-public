/-
  Proofs for the conditional composition between TH-000235 (CI seam
  accessibility in a compact confined domain) and TH-000252 (aggregation
  structure to accessible-configuration confinement).

  The helper lemmas combine only the two accepted interfaces:

  * right-hand pointwise potential order gives accessible-domain inclusion;
  * left-hand seam-accessibility dichotomy and positive-gap theorem act on the
    solution accessible domain, transferred to the aggregate domain by the
    right-hand inclusion;
  * right-hand extended-barrier convention evaluates to `⊤` when the funnel
    avoids the seam, while a finite aggregate barrier forces a zero-gap point
    on the seam;
  * left path exclusion is transported to the smaller aggregate domain.

  证明：仅组合双方已接受接口；把右侧可达域包含、势垒约定与左侧缝可达性、正能隙和
  路径排除结论结合。所有桥前提都是显式假设。
-/

import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ChemRelation

open ChemLean.AIES

noncomputable section

variable {Q : Type*} [TopologicalSpace Q]

/-- Right-hand domain inclusion, rewritten with the bridge identification of
the left domain. -/
theorem agg_subset_domain
    (F0 U_sol U_agg : Potential Q) (hU : ∀ q, U_sol q ≤ U_agg q) (E : ℝ)
    (D : Set Q) (hD : DomainIdentification D F0 U_sol E) :
    ChemLean.AIES.accessibleDomain F0 U_agg E ⊆ D := by
  rw [hD]
  exact ChemLean.AIES.accessible_agg_subset_sol F0 U_sol U_agg hU E

/-- Left-hand seam-accessibility dichotomy for a compact domain. -/
theorem gap_dichotomy_on_domain (a b d : Q → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    {D : Set Q} (hcompact : IsCompact D) :
    (∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q) ∨
      (∃ q ∈ D, CISEAM.gap a b d q = 0) :=
  CISEAM.seam_accessibility_dichotomy a b d ha hb hd hcompact

/-- Right-hand barrier monotonicity under the two explicit finiteness
hypotheses. -/
theorem barrier_monotone
    (F0 U_sol U_agg : Potential Q) (C : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q)
    (hSolFinite : ChemLean.AIES.BarrierFinite (effectivePotential F0 U_sol) F_R
      (accessibleDomain F0 U_sol E) C)
    (hAggFinite : ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
      (accessibleDomain F0 U_agg E) C) :
    barrier (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C ≤
      barrier (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C :=
  ChemLean.AIES.barrier_sol_le_agg F0 U_sol U_agg C E F_R hU hSolFinite hAggFinite

/-- A finite aggregate-side barrier forces a zero-gap point in the aggregate
accessible domain when the funnel is the left-hand seam. -/
theorem finiteAggBarrier_gives_zeroGap
    (a b d : Q → ℝ) (F0 U_sol U_agg : Potential Q) (C : Set Q) (E F_R : ℝ)
    (hC : FunnelIdentification C a b d)
    (hAggFinite : ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
      (accessibleDomain F0 U_agg E) C) :
    ∃ q ∈ accessibleDomain F0 U_agg E, CISEAM.gap a b d q = 0 := by
  obtain ⟨q, hq⟩ := hAggFinite.nonempty
  obtain ⟨hqD, hqC⟩ := hq
  have hqSeam : q ∈ CISEAM.seam a b d := by
    rw [hC] at hqC
    exact hqC
  have hne : (accessibleDomain F0 U_agg E ∩ CISEAM.seam a b d).Nonempty :=
    ⟨q, hqD, hqSeam⟩
  exact CISEAM.exists_zero_gap_of_inter_nonempty a b d hne

/-- Seam avoidance of the left domain rewrites the right-hand barrier to `⊤`
on both sides. -/
theorem seamAvoidance_barrier_top
    (a b d : Q → ℝ) (F0 U_sol U_agg : Potential Q) (C D : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q) (hD : DomainIdentification D F0 U_sol E)
    (hdisj : D ∩ C = ∅) :
    ChemLean.AIES.barrier (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C = ⊤ ∧
      ChemLean.AIES.barrier (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C = ⊤ := by
  have hsub : accessibleDomain F0 U_agg E ⊆ D :=
    agg_subset_domain F0 U_sol U_agg hU E D hD
  have hSolDisj : accessibleDomain F0 U_sol E ∩ C = ∅ := by
    rw [← hD]
    exact hdisj
  refine ⟨?_, ?_⟩
  · exact ChemLean.AIES.barrier_of_empty (effectivePotential F0 U_sol) F_R
      (accessibleDomain F0 U_sol E) C hSolDisj
  · have hAggDisj : accessibleDomain F0 U_agg E ∩ C = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro q hq
      have hqD : q ∈ D := hsub hq.1
      have hqInter : q ∈ D ∩ C := ⟨hqD, hq.2⟩
      rw [hdisj] at hqInter
      exact (Set.notMem_empty q) hqInter
    exact ChemLean.AIES.barrier_of_empty (effectivePotential F0 U_agg) F_R
      (accessibleDomain F0 U_agg E) C hAggDisj

/-- Left-hand path exclusion is inherited by the right-hand aggregate
accessible domain when the funnel is the seam. -/
theorem seamAvoidance_noPath
    (a b d : Q → ℝ) (C D Dagg : Set Q)
    (hC : FunnelIdentification C a b d)
    (hsub : Dagg ⊆ D) (hdisj : D ∩ C = ∅) (γ : CISEAM.ConfinedPath Dagg) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ C := by
  have hdisjSeam : D ∩ CISEAM.seam a b d = ∅ := by
    rw [hC] at hdisj
    exact hdisj
  let γD : CISEAM.ConfinedPath D :=
    { toFun := γ.toFun
      continuous_toFun := γ.continuous_toFun
      mem_Icc := fun t ht => hsub (γ.mem_Icc t ht) }
  intro t ht hCt
  have hCSeam : γ.toFun t ∈ CISEAM.seam a b d := by
    rw [hC] at hCt
    exact hCt
  exact CISEAM.no_path_reaches_seam a b d hdisjSeam γD t ht hCSeam

/-- Seam avoidance gives the left-hand uniform positive gap, via the bridge
funnel identification. -/
theorem seamAvoidance_positiveGap
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (C D : Set Q) (hC : FunnelIdentification C a b d)
    (hcompact : IsCompact D) (hdisj : D ∩ C = ∅) :
    ∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q := by
  have hdisjSeam : D ∩ CISEAM.seam a b d = ∅ := by
    rw [hC] at hdisj
    exact hdisj
  exact CISEAM.exists_pos_gap_of_seam_disjoint a b d ha hb hd hcompact hdisjSeam

/-- Seam avoidance is incompatible with either side's explicit finite-barrier
hypothesis. -/
theorem seamAvoidance_not_barrierFinite
    (a b d : Q → ℝ) (F0 U_sol U_agg : Potential Q) (C D : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q) (hD : DomainIdentification D F0 U_sol E)
    (hdisj : D ∩ C = ∅) :
    ¬ ChemLean.AIES.BarrierFinite (effectivePotential F0 U_sol) F_R
        (accessibleDomain F0 U_sol E) C ∧
      ¬ ChemLean.AIES.BarrierFinite (effectivePotential F0 U_agg) F_R
        (accessibleDomain F0 U_agg E) C := by
  have htop := seamAvoidance_barrier_top a b d F0 U_sol U_agg C D E F_R hU hD hdisj
  constructor
  · intro hfin
    exact (ChemLean.AIES.barrier_ne_top_of_finite (effectivePotential F0 U_sol) F_R
      (accessibleDomain F0 U_sol E) C hfin) htop.1
  · intro hfin
    exact (ChemLean.AIES.barrier_ne_top_of_finite (effectivePotential F0 U_agg) F_R
      (accessibleDomain F0 U_agg E) C hfin) htop.2

/-- The left-hand seam-disjointness criterion transferred to the right-hand
funnel: avoiding `C` is equivalent to pointwise strict gap positivity on `D`. -/
theorem seamAvoidance_iff_positive
    (a b d : Q → ℝ) (C D : Set Q) (hC : FunnelIdentification C a b d) :
    D ∩ C = ∅ ↔ ∀ q ∈ D, 0 < CISEAM.gap a b d q := by
  rw [hC]
  exact CISEAM.seam_disjoint_iff_gap_pos a b d D

/-- A singleton funnel at a point where the shifted potential vanishes gives a
finite barrier. -/
theorem barrierFinite_singleton {Q : Type*} (F : Potential Q) (F_R : ℝ)
    (D : Set Q) (q0 : Q) (hD : q0 ∈ D) (hval : F q0 - F_R = 0) :
    ChemLean.AIES.BarrierFinite F F_R D {q0} := by
  constructor
  · exact ⟨q0, hD, Set.mem_singleton q0⟩
  · refine ⟨0, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    have hq0 : q = q0 := by simpa using hq.2
    subst q
    simp [hval]

end

end ChemRelation
