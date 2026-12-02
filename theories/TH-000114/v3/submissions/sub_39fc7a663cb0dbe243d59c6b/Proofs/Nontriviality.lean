import Proofs.Main
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

namespace GibbsPhaseRule

open ChemLean.Kernel

private def binaryTwoPhaseModel : NonReactingEquilibrium where
  components := 2
  phases := 2
  components_pos := by norm_num
  phases_pos := by norm_num
  coexistence_admissible := by norm_num
  variableCount := 6
  thermalConstraints := 1
  mechanicalConstraints := 1
  chemicalConstraints := 2
  variableCount_eq := by norm_num
  thermalConstraints_eq := by norm_num
  mechanicalConstraints_eq := by norm_num
  chemicalConstraints_eq := by norm_num

private def singleReactionData : Fin 1 → ReactionStoichiometry (Fin 3) :=
  fun _ => { coeff := fun i => if i = 0 then 1 else -1 }

private theorem singleReactionData_independent :
    LinearIndependent ℝ (fun j => (singleReactionData j).coeff) := by
  rw [linearIndependent_unique_iff]
  intro h
  have h0 := congrFun h (0 : Fin 3)
  norm_num [singleReactionData] at h0

private def reactingExampleModel : ReactingEquilibrium where
  species := 3
  independentReactions := 1
  phases := 2
  species_pos := by norm_num
  reactions_lt_species := by norm_num
  phases_pos := by norm_num
  coexistence_admissible := by norm_num
  reactionData := singleReactionData
  reactionData_independent := singleReactionData_independent
  variableCount := 8
  thermalConstraints := 1
  mechanicalConstraints := 1
  phaseChemicalConstraints := 3
  reactionConstraints := 1
  variableCount_eq := by norm_num
  thermalConstraints_eq := by norm_num
  mechanicalConstraints_eq := by norm_num
  phaseChemicalConstraints_eq := by norm_num
  reactionConstraints_eq := by norm_num

/-- A concrete binary two-phase witness gives $F=2$ and $F'=0$.
具体二元二相见证给出 $F=2$ 与 $F'=0$；证明调用两个非反应主定理。 -/
theorem nonReacting_binary_two_phase :
    nonReactingDegrees 6 1 1 2 = 2 ∧ nonReactingDegrees 6 1 1 2 - 2 = 0 := by
  have hF : binaryTwoPhaseModel.degreesOfFreedom = 2 := by
    calc
      binaryTwoPhaseModel.degreesOfFreedom =
          (binaryTwoPhaseModel.components : ℤ) - (binaryTwoPhaseModel.phases : ℤ) + 2 :=
        gibbs_phase_rule binaryTwoPhaseModel
      _ = 2 := by norm_num [binaryTwoPhaseModel]
  have hFixed : binaryTwoPhaseModel.fixedTpDegreesOfFreedom = 0 := by
    calc
      binaryTwoPhaseModel.fixedTpDegreesOfFreedom =
          (binaryTwoPhaseModel.components : ℤ) - (binaryTwoPhaseModel.phases : ℤ) :=
        fixed_temperature_pressure binaryTwoPhaseModel (by norm_num [binaryTwoPhaseModel])
      _ = 0 := by norm_num [binaryTwoPhaseModel]
  constructor
  · simpa [binaryTwoPhaseModel, NonReactingEquilibrium.degreesOfFreedom] using hF
  · simpa [binaryTwoPhaseModel, NonReactingEquilibrium.fixedTpDegreesOfFreedom,
      NonReactingEquilibrium.degreesOfFreedom] using hFixed

/-- A three-species, one-reaction, two-phase witness gives $F=2=N-r-P+2$.
三物种、一个线性独立反应、二相的具体见证给出 $F=2=N-r-P+2$。 -/
theorem reacting_single_reaction :
    reactingDegrees 8 1 1 3 1 = 2 ∧
      reactingDegrees 8 1 1 3 1 = independentComponents 3 1 - 2 + 2 := by
  have hF : reactingExampleModel.degreesOfFreedom = 2 := by
    calc
      reactingExampleModel.degreesOfFreedom =
          (reactingExampleModel.species : ℤ) -
            (reactingExampleModel.independentReactions : ℤ) -
            (reactingExampleModel.phases : ℤ) + 2 :=
        reacting_phase_rule reactingExampleModel
      _ = 2 := by norm_num [reactingExampleModel]
  have hC := reacting_component_count reactingExampleModel
  constructor
  · simpa [reactingExampleModel, ReactingEquilibrium.degreesOfFreedom] using hF
  · simpa [reactingExampleModel, ReactingEquilibrium.degreesOfFreedom] using hC

/-- One additional independent constraint lowers the binary two-phase value from $2$ to $1$.
一个额外独立约束把二元二相见证的自由度从 $2$ 降为 $1$。 -/
theorem additional_constraint_witness :
    constrainedDegrees (nonReactingDegrees 6 1 1 2) 1 = 1 := by
  have hF : binaryTwoPhaseModel.degreesOfFreedom = 2 := by
    calc
      binaryTwoPhaseModel.degreesOfFreedom =
          (binaryTwoPhaseModel.components : ℤ) - (binaryTwoPhaseModel.phases : ℤ) + 2 :=
        gibbs_phase_rule binaryTwoPhaseModel
      _ = 2 := by norm_num [binaryTwoPhaseModel]
  have hExtra : (1 : ℤ) ≤ binaryTwoPhaseModel.degreesOfFreedom := by
    calc
      (1 : ℤ) ≤ 2 := by norm_num
      _ = binaryTwoPhaseModel.degreesOfFreedom := hF.symm
  have h := additional_independent_constraints binaryTwoPhaseModel 1 hExtra
  simpa [ConstrainedPhaseRuleStatement, binaryTwoPhaseModel,
    NonReactingEquilibrium.degreesOfFreedom, constrainedDegrees] using h

end GibbsPhaseRule
