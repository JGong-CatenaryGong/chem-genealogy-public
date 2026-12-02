import ChemLean.Kernel.Stoichiometry
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace GibbsPhaseRule

open ChemLean.Kernel

/-- Arithmetic constraint balance for a nonreacting phase equilibrium.
各相组成归一化、热平衡、力平衡和化学势平衡的显式整数计数模型。 -/
structure NonReactingEquilibrium where
  components : ℕ
  phases : ℕ
  components_pos : 0 < components
  phases_pos : 0 < phases
  coexistence_admissible : (phases : ℤ) ≤ (components : ℤ) + 2
  variableCount : ℤ
  thermalConstraints : ℤ
  mechanicalConstraints : ℤ
  chemicalConstraints : ℤ
  variableCount_eq :
    variableCount = (phases : ℤ) * ((components : ℤ) - 1) + 2 * phases
  thermalConstraints_eq : thermalConstraints = (phases : ℤ) - 1
  mechanicalConstraints_eq : mechanicalConstraints = (phases : ℤ) - 1
  chemicalConstraints_eq :
    chemicalConstraints = (components : ℤ) * ((phases : ℤ) - 1)

/-- Variables minus independent thermal, mechanical, and chemical-potential equations.
变量数减去独立热、力和化学势平衡方程数。 -/
def nonReactingDegrees
    (variableCount thermalConstraints mechanicalConstraints chemicalConstraints : ℤ) : ℤ :=
  variableCount - thermalConstraints - mechanicalConstraints - chemicalConstraints

namespace NonReactingEquilibrium

/-- Independent intensive degrees of freedom before fixing temperature and pressure.
固定温度和压力之前的独立强度自由度。 -/
def degreesOfFreedom (M : NonReactingEquilibrium) : ℤ :=
  nonReactingDegrees M.variableCount M.thermalConstraints
    M.mechanicalConstraints M.chemicalConstraints

/-- Remaining composition degrees after temperature and pressure are fixed.
固定温度和压力后剩余的组成自由度。 -/
def fixedTpDegreesOfFreedom (M : NonReactingEquilibrium) : ℤ :=
  M.degreesOfFreedom - 2

end NonReactingEquilibrium

/-- Arithmetic constraint balance for a reacting phase equilibrium.
反应数据使用共享 kernel 的化学计量结构；独立反应数就是线性独立反应约束数。 -/
structure ReactingEquilibrium where
  species : ℕ
  independentReactions : ℕ
  phases : ℕ
  species_pos : 0 < species
  reactions_lt_species : independentReactions < species
  phases_pos : 0 < phases
  coexistence_admissible :
    (phases : ℤ) ≤ (species : ℤ) - (independentReactions : ℤ) + 2
  reactionData : Fin independentReactions → ReactionStoichiometry (Fin species)
  reactionData_independent :
    LinearIndependent ℝ (fun j => (reactionData j).coeff)
  variableCount : ℤ
  thermalConstraints : ℤ
  mechanicalConstraints : ℤ
  phaseChemicalConstraints : ℤ
  reactionConstraints : ℤ
  variableCount_eq :
    variableCount = (phases : ℤ) * ((species : ℤ) - 1) + 2 * phases
  thermalConstraints_eq : thermalConstraints = (phases : ℤ) - 1
  mechanicalConstraints_eq : mechanicalConstraints = (phases : ℤ) - 1
  phaseChemicalConstraints_eq :
    phaseChemicalConstraints = (species : ℤ) * ((phases : ℤ) - 1)
  reactionConstraints_eq : reactionConstraints = (independentReactions : ℤ)

/-- Variables minus independent phase-equilibrium and reaction-equilibrium equations.
变量数减去独立相平衡与反应平衡方程数。 -/
def reactingDegrees
    (variableCount thermalConstraints mechanicalConstraints
      phaseChemicalConstraints reactionConstraints : ℤ) : ℤ :=
  variableCount - thermalConstraints - mechanicalConstraints -
    phaseChemicalConstraints - reactionConstraints

namespace ReactingEquilibrium

/-- Independent intensive degrees of freedom of the reacting equilibrium model.
反应平衡模型的独立强度自由度。 -/
def degreesOfFreedom (M : ReactingEquilibrium) : ℤ :=
  reactingDegrees M.variableCount M.thermalConstraints M.mechanicalConstraints
    M.phaseChemicalConstraints M.reactionConstraints

end ReactingEquilibrium

/-- Independent component count induced by species and independent reactions.
由物种数与独立反应数给出的独立组元数。 -/
def independentComponents (species independentReactions : ℕ) : ℤ :=
  (species : ℤ) - (independentReactions : ℤ)

/-- Degrees left after additional independent constraints with no new variables.
不引入新变量的额外独立约束所剩余的自由度。 -/
def constrainedDegrees (degrees : ℤ) (additionalConstraints : ℕ) : ℤ :=
  degrees - (additionalConstraints : ℤ)

end GibbsPhaseRule
