import Proofs.LeftInterface
import Proofs.RightInterface

/-
  Bridge definitions for TH-000252 (left) and TH-000234 (right).

  The right model is projected from the left data by using the left
  solution-environment effective potential as the right model's single common
  free energy. The left accessible-domain theorem discharges the right domain
  inclusion field. The right energy/reference condition is not proved by the
  left theory and remains the explicit `bridgePremise` hypothesis.
-/

noncomputable section

namespace ChemRelation

/-- The additional energy/reference premise required by the right model.
    It is exactly the right theory's condition on its relevant accessible set,
    instantiated by the left solution effective potential and solution domain. -/
def bridgePremise {Q : Type*} (F0 U_sol : ChemLean.AIES.Potential Q)
    (E F_R : ℝ) : Prop :=
  ∀ q ∈ ChemLean.AIES.accessibleDomain F0 U_sol E,
    F_R ≤ ChemLean.AIES.effectivePotential F0 U_sol q

/-- Explicit symbol mapping from the left potential/sublevel model to the
    right hard-confinement model. No equality of the left aggregate effective
    potential with the right common potential is asserted. -/
def toRightModel {Q : Type*}
    (F0 U_sol U_agg : ChemLean.AIES.Potential Q) (C : Set Q) (E F_R : ℝ)
    (hU : ∀ q, U_sol q ≤ U_agg q)
    (hBridge : bridgePremise F0 U_sol E F_R) :
    RIMCONF.ConfinementModel Q where
  coordinate := RIMCONF.MotionCoordinate.torsional
  F := ChemLean.AIES.effectivePotential F0 U_sol
  FR := F_R
  Dsol := ChemLean.AIES.accessibleDomain F0 U_sol E
  Dagg := ChemLean.AIES.accessibleDomain F0 U_agg E
  C := C
  Dagg_subset_Dsol :=
    ChemLean.AIES.accessible_agg_subset_sol F0 U_sol U_agg hU E
  energy_ge_reference := hBridge

/-- The conclusion of `RIMCONF.rimconf_main`, stated as a mapped interface
    predicate so the relation result can refer to the whole right endpoint. -/
def RightMainConclusion {Q : Type*} [TopologicalSpace Q]
    (M : RIMCONF.ConfinementModel Q) (A kB T : ℝ) : Prop :=
  ((M.Dagg ∩ M.C).Nonempty →
      RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg) ∧
  (M.Dagg ∩ M.C = ∅ →
      ¬ ∃ γ : ℝ → Q, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧
        ∃ t, γ t ∈ M.C) ∧
  RIMCONF.domainRate M A kB T M.Dagg ≤
    RIMCONF.domainRate M A kB T M.Dsol

end ChemRelation
