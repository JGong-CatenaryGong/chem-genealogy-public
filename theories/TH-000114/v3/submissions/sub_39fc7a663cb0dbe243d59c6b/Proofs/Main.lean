import Statements
import Mathlib.Tactic.Ring

namespace GibbsPhaseRule

open ChemLean.Kernel

/-- Fully unpacked arithmetic derivation of the nonreacting phase rule.
非反应相律的完全解包算术推导；全部计数与适用域假设均为显式参数。 -/
theorem gibbs_phase_rule_unpacked
    (components phases : ℕ)
    (variableCount thermalConstraints mechanicalConstraints chemicalConstraints : ℤ)
    (_hComponents : 0 < components)
    (_hPhases : 0 < phases)
    (_hCoexistence : (phases : ℤ) ≤ (components : ℤ) + 2)
    (hVariables :
      variableCount = (phases : ℤ) * ((components : ℤ) - 1) + 2 * phases)
    (hThermal : thermalConstraints = (phases : ℤ) - 1)
    (hMechanical : mechanicalConstraints = (phases : ℤ) - 1)
    (hChemical :
      chemicalConstraints = (components : ℤ) * ((phases : ℤ) - 1)) :
    nonReactingDegrees variableCount thermalConstraints mechanicalConstraints
      chemicalConstraints = (components : ℤ) - (phases : ℤ) + 2 := by
  unfold nonReactingDegrees
  rw [hVariables, hThermal, hMechanical, hChemical]
  ring

/-- Gibbs phase rule $F=C-P+2$ for the declared nonreacting equilibrium model.
所声明非反应平衡模型的 Gibbs 相律 $F=C-P+2$。 -/
theorem gibbs_phase_rule (M : NonReactingEquilibrium) :
    NonReactingPhaseRuleStatement M := by
  change nonReactingDegrees M.variableCount M.thermalConstraints
    M.mechanicalConstraints M.chemicalConstraints =
      (M.components : ℤ) - (M.phases : ℤ) + 2
  exact gibbs_phase_rule_unpacked
    M.components M.phases M.variableCount M.thermalConstraints
    M.mechanicalConstraints M.chemicalConstraints
    M.components_pos M.phases_pos M.coexistence_admissible
    M.variableCount_eq M.thermalConstraints_eq M.mechanicalConstraints_eq
    M.chemicalConstraints_eq

/-- Fixing temperature and pressure leaves $F'=C-P$ composition degrees.
在可行的固定温度、压力条件下，剩余组成自由度为 $F'=C-P$。 -/
theorem fixed_temperature_pressure (M : NonReactingEquilibrium)
    (_hFixed : M.phases ≤ M.components) :
    FixedTemperaturePressureStatement M := by
  change M.degreesOfFreedom - 2 = (M.components : ℤ) - (M.phases : ℤ)
  have h := gibbs_phase_rule M
  change M.degreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ) + 2 at h
  rw [h]
  ring

/-- Fully unpacked arithmetic derivation of the reacting phase rule.
反应相律的完全解包算术推导，显式携带化学计量系数族的线性独立性。 -/
theorem reacting_phase_rule_unpacked
    (species independentReactions phases : ℕ)
    (reactionData : Fin independentReactions → ReactionStoichiometry (Fin species))
    (variableCount thermalConstraints mechanicalConstraints
      phaseChemicalConstraints reactionConstraints : ℤ)
    (_hSpecies : 0 < species)
    (_hReactions : independentReactions < species)
    (_hPhases : 0 < phases)
    (_hIndependent : LinearIndependent ℝ (fun j => (reactionData j).coeff))
    (_hCoexistence :
      (phases : ℤ) ≤ (species : ℤ) - (independentReactions : ℤ) + 2)
    (hVariables :
      variableCount = (phases : ℤ) * ((species : ℤ) - 1) + 2 * phases)
    (hThermal : thermalConstraints = (phases : ℤ) - 1)
    (hMechanical : mechanicalConstraints = (phases : ℤ) - 1)
    (hPhaseChemical :
      phaseChemicalConstraints = (species : ℤ) * ((phases : ℤ) - 1))
    (hReaction : reactionConstraints = (independentReactions : ℤ)) :
    reactingDegrees variableCount thermalConstraints mechanicalConstraints
      phaseChemicalConstraints reactionConstraints =
        (species : ℤ) - (independentReactions : ℤ) - (phases : ℤ) + 2 := by
  unfold reactingDegrees
  rw [hVariables, hThermal, hMechanical, hPhaseChemical, hReaction]
  ring

/-- Reacting Gibbs phase rule $F=N-r-P+2$.
反应体系的 Gibbs 相律 $F=N-r-P+2$。 -/
theorem reacting_phase_rule (M : ReactingEquilibrium) :
    ReactingPhaseRuleStatement M := by
  change reactingDegrees M.variableCount M.thermalConstraints M.mechanicalConstraints
    M.phaseChemicalConstraints M.reactionConstraints =
      (M.species : ℤ) - (M.independentReactions : ℤ) - (M.phases : ℤ) + 2
  exact reacting_phase_rule_unpacked
    M.species M.independentReactions M.phases M.reactionData M.variableCount
    M.thermalConstraints M.mechanicalConstraints M.phaseChemicalConstraints
    M.reactionConstraints M.species_pos M.reactions_lt_species M.phases_pos
    M.reactionData_independent M.coexistence_admissible M.variableCount_eq
    M.thermalConstraints_eq M.mechanicalConstraints_eq M.phaseChemicalConstraints_eq
    M.reactionConstraints_eq

/-- Component form of the reacting phase rule, with $C=N-r$.
以 $C=N-r$ 写出的反应相律组元形式。 -/
theorem reacting_component_count (M : ReactingEquilibrium) :
    M.degreesOfFreedom =
      independentComponents M.species M.independentReactions - (M.phases : ℤ) + 2 := by
  have h := reacting_phase_rule M
  change M.degreesOfFreedom =
    (M.species : ℤ) - (M.independentReactions : ℤ) - (M.phases : ℤ) + 2 at h
  rw [h]
  unfold independentComponents
  ring

/-- Each additional independent constraint, with no new variables, subtracts one degree.
每个不引入新变量的额外独立约束使自由度减一。 -/
theorem additional_independent_constraints (M : NonReactingEquilibrium)
    (additionalConstraints : ℕ)
    (_hExtra : (additionalConstraints : ℤ) ≤ M.degreesOfFreedom) :
    ConstrainedPhaseRuleStatement M additionalConstraints := by
  change M.degreesOfFreedom - (additionalConstraints : ℤ) =
    (M.components : ℤ) - (M.phases : ℤ) + 2 - (additionalConstraints : ℤ)
  have h := gibbs_phase_rule M
  change M.degreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ) + 2 at h
  rw [h]

end GibbsPhaseRule
