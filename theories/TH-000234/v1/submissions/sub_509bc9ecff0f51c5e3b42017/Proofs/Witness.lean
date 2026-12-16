/-
  Concrete non-vacuity and nontriviality witnesses for TH-000234 (RIMCONF).
-/
import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Classical

namespace RIMCONF

/-- Two-point witness free-energy landscape on `Bool`: `false ↦ 0`,
    `true ↦ 2`. -/
def witnessF : Bool → ℝ
  | false => 0
  | true => 2

/-- Solution-environment witness with no restriction of the accessible domain:
    `Dsol = univ`, `Dagg = {true}`, funnel `C = univ`, and `FR = 0`. -/
def witnessSolModel : ConfinementModel Bool where
  coordinate := MotionCoordinate.torsional
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := {true}
  C := Set.univ
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    cases q <;> norm_num [witnessF]

/-- Empty-funnel witness: aggregate domain `{true}` and funnel `{false}` are
    disjoint. -/
def witnessEmptyModel : ConfinementModel Bool where
  coordinate := MotionCoordinate.vibrational
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := {true}
  C := {false}
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    cases q <;> norm_num [witnessF]

/-- Unconfined aggregate witness: `Dagg = Dsol = univ`, so aggregation imposes
    no additional restriction and need not raise the barrier. -/
def witnessNoConfinementModel : ConfinementModel Bool where
  coordinate := MotionCoordinate.torsional
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := Set.univ
  C := Set.univ
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    cases q <;> norm_num [witnessF]

lemma witness_sol_barrier :
    domainBarrier witnessSolModel witnessSolModel.Dsol = ((0 : ℝ) : WithTop ℝ) := by
  unfold domainBarrier barrier
  simp [witnessSolModel, witnessF]

lemma witness_agg_barrier :
    domainBarrier witnessSolModel witnessSolModel.Dagg = ((2 : ℝ) : WithTop ℝ) := by
  unfold domainBarrier barrier
  simp [witnessSolModel, witnessF]

lemma witness_empty_disjoint :
    witnessEmptyModel.Dagg ∩ witnessEmptyModel.C = ∅ := by
  ext q
  simp [witnessEmptyModel]

lemma witness_empty_agg_barrier :
    domainBarrier witnessEmptyModel witnessEmptyModel.Dagg = ⊤ := by
  unfold domainBarrier barrier
  rw [witness_empty_disjoint]
  simp

lemma witness_empty_sol_barrier :
    domainBarrier witnessEmptyModel witnessEmptyModel.Dsol = ((0 : ℝ) : WithTop ℝ) := by
  unfold domainBarrier barrier
  simp [witnessEmptyModel, witnessF]

lemma witness_no_confinement_barriers_equal :
    domainBarrier witnessNoConfinementModel witnessNoConfinementModel.Dagg =
      domainBarrier witnessNoConfinementModel witnessNoConfinementModel.Dsol := by
  rfl

lemma witness_sol_rate :
    domainRate witnessSolModel 1 1 1 witnessSolModel.Dsol = 1 := by
  unfold domainRate
  rw [witness_sol_barrier, rateConstant_coe]
  norm_num

lemma witness_agg_rate :
    domainRate witnessSolModel 1 1 1 witnessSolModel.Dagg = Real.exp (-2) := by
  unfold domainRate
  rw [witness_agg_barrier, rateConstant_coe]
  norm_num

lemma witness_empty_agg_rate :
    domainRate witnessEmptyModel 1 1 1 witnessEmptyModel.Dagg = 0 := by
  unfold domainRate
  rw [witness_empty_agg_barrier]
  exact rateConstant_top 1 1 1

lemma witness_empty_sol_rate :
    domainRate witnessEmptyModel 1 1 1 witnessEmptyModel.Dsol = 1 := by
  unfold domainRate
  rw [witness_empty_sol_barrier, rateConstant_coe]
  norm_num

lemma witness_strict_barrier_order :
    domainBarrier witnessSolModel witnessSolModel.Dsol <
      domainBarrier witnessSolModel witnessSolModel.Dagg := by
  rw [witness_sol_barrier, witness_agg_barrier]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

lemma witness_rate_order :
    domainRate witnessSolModel 1 1 1 witnessSolModel.Dagg <
      domainRate witnessSolModel 1 1 1 witnessSolModel.Dsol := by
  rw [witness_agg_rate, witness_sol_rate]
  simp

end RIMCONF
