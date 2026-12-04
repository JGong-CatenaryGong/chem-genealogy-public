/-
  INTERFACE COPY (left endpoint) — THEORY TH-000114, version 3.
  Gibbs Phase Rule (namespace `GibbsPhaseRule`).

  Provenance:
  * accepted formalization submission: sub_39fc7a663cb0dbe243d59c6b
  * repository path: theories/TH-000114/v3/submissions/sub_39fc7a663cb0dbe243d59c6b
  * repo commit: 51bccab9b48b907ea7ad080cd2e5664be3f90021
  * accepted module: `Theory` (entry file Theory.lean)
  * accepted primary declaration: `GibbsPhaseRule.gibbs_phase_rule`

  Why a copy: both accepted artifacts declare their root module as `Theory`,
  so they cannot be imported simultaneously into one module tree without a
  module-name clash. Relation discipline v2 §3 permits a source-annotated
  interface copy. The declarations below are copied verbatim from the accepted
  artifact, with the same names, namespaces, signatures, and proof texts.

  Copied source files (concatenated, namespace wrappers removed):
  * `Definitions.lean` — `NonReactingEquilibrium`, `nonReactingDegrees`,
    `ReactingEquilibrium`, `reactingDegrees`, `independentComponents`,
    `constrainedDegrees` and the projection definitions;
  * `Statements.lean` — `NonReactingPhaseRuleStatement`,
    `FixedTemperaturePressureStatement`, `ReactingPhaseRuleStatement`,
    `ConstrainedPhaseRuleStatement`;
  * `Proofs/Main.lean` — `gibbs_phase_rule_unpacked`, `gibbs_phase_rule`,
    `fixed_temperature_pressure`, `reacting_phase_rule_unpacked`,
    `reacting_phase_rule`, `reacting_component_count`,
    `additional_independent_constraints`;
  * `Proofs/Nontriviality.lean` — the concrete witnesses
    `nonReacting_binary_two_phase`, `reacting_single_reaction`,
    `additional_constraint_witness` (with their private model data).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

import ChemLean.Kernel.Stoichiometry
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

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

/-- Theory Card formula $F=C-P+2$ for a nonreacting equilibrium.
理论卡中非反应平衡体系的公式 $F=C-P+2$。 -/
abbrev NonReactingPhaseRuleStatement (M : NonReactingEquilibrium) : Prop :=
  M.degreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ) + 2

/-- Theory Card formula $F'=C-P$ after temperature and pressure are fixed.
理论卡中固定温度和压力后的公式 $F'=C-P$。 -/
abbrev FixedTemperaturePressureStatement (M : NonReactingEquilibrium) : Prop :=
  M.fixedTpDegreesOfFreedom = (M.components : ℤ) - (M.phases : ℤ)

/-- Theory Card formula $F=N-r-P+2$ for reacting equilibrium.
理论卡中反应平衡体系的公式 $F=N-r-P+2$。 -/
abbrev ReactingPhaseRuleStatement (M : ReactingEquilibrium) : Prop :=
  M.degreesOfFreedom =
    (M.species : ℤ) - (M.independentReactions : ℤ) - (M.phases : ℤ) + 2

/-- Reduction by additional independent constraints, without new variables.
额外独立约束在不引入新变量时逐项减少自由度。 -/
abbrev ConstrainedPhaseRuleStatement
    (M : NonReactingEquilibrium) (additionalConstraints : ℕ) : Prop :=
  constrainedDegrees M.degreesOfFreedom additionalConstraints =
    (M.components : ℤ) - (M.phases : ℤ) + 2 - (additionalConstraints : ℤ)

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
