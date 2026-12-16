/-
Definitions for TH-000238: Preformed Dimer Mass-Action Population Model.

The model describes ground-state association `2M ⇌ D`.  The association
constant `K = [D]/[M]^2 > 0` and the total monomer-unit concentration
`C = [M] + 2[D] > 0` are real-valued model parameters.  The equilibrium
monomer and dimer concentrations are built from the positive root of the
mass-action quadratic, and the fractions are `m/C` and `2d/C`.

The unit convention records reuse `ChemLean.Kernel.Units.QuantityConvention`,
and the reaction stoichiometry reuses
`ChemLean.Kernel.Stoichiometry.ReactionStoichiometry`.  No excited-state
species, emission rate, diffusion coefficient, or time coordinate is part of
this ground-state model.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Stoichiometry
import Mathlib.Analysis.Real.Sqrt

namespace DIMEREQ

noncomputable section

/-- Convention record for the monomer concentration `m = [M]`. -/
def monomerConcentrationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "[M]"
    unit := "mol/L"
    reference := "homogeneous ground-state association model 2M ⇌ D" }

/-- Convention record for the dimer concentration `d = [D]`. -/
def dimerConcentrationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "[D]"
    unit := "mol/L"
    reference := "homogeneous ground-state association model 2M ⇌ D" }

/-- Convention record for the association constant `K = [D]/[M]^2`. -/
def associationConstantConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "K"
    unit := "L/mol"
    reference := "mass-action association constant for 2M ⇌ D, K = [D]/[M]^2" }

/-- Convention record for the total monomer-unit concentration `C = [M] + 2[D]`. -/
def totalConcentrationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "C"
    unit := "mol/L"
    reference := "total monomer-unit concentration [M] + 2[D]" }

/-- Convention record for the monomer fraction `m/C`. -/
def monomerFractionConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "f_M"
    unit := "1"
    reference := "monomer fraction m/C" }

/-- Convention record for the dimer-unit fraction `2d/C`. -/
def dimerFractionConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "f_D"
    unit := "1"
    reference := "dimer-unit fraction 2d/C" }

/-- Species of the ground-state association model `2M ⇌ D`. -/
inductive Species where
  | monomer
  | dimer
  deriving DecidableEq, Repr

/-- Reaction stoichiometry for `2M ⇌ D`: reactant `M` has coefficient `-2`,
product `D` has coefficient `1`. -/
def associationStoichiometry : ChemLean.Kernel.ReactionStoichiometry Species :=
  { coeff := fun
      | Species.monomer => -2
      | Species.dimer => 1 }

/-- Monomer-unit count of each species: one unit per `M`, two units per `D`. -/
def monomerUnitCount : Species → ℝ
  | Species.monomer => 1
  | Species.dimer => 2

/-- The square-root discriminant `s = √(1 + 8KC)` of the mass-action
quadratic `2K m^2 + m - C = 0`. -/
def discriminantSqrt (K C : ℝ) : ℝ :=
  Real.sqrt (1 + 8 * K * C)

/-- Equilibrium monomer concentration
`m = (√(1 + 8KC) - 1) / (4K)`. -/
def monomerConc (K C : ℝ) : ℝ :=
  (discriminantSqrt K C - 1) / (4 * K)

/-- Equilibrium dimer concentration `d = K m^2`. -/
def dimerConc (K C : ℝ) : ℝ :=
  K * (monomerConc K C) ^ 2

/-- Monomer fraction `m/C`. -/
def monomerFraction (K C : ℝ) : ℝ :=
  monomerConc K C / C

/-- Dimer-unit fraction `2d/C`. -/
def dimerFraction (K C : ℝ) : ℝ :=
  2 * dimerConc K C / C

/-- `(m, d)` is a positive mass-action equilibrium state for association
constant `K` and total monomer-unit concentration `C` when `m > 0`, `d > 0`,
`K = d/m^2`, and `C = m + 2d`. -/
def IsPositiveEquilibrium (K C m d : ℝ) : Prop :=
  0 < m ∧ 0 < d ∧ K = d / m ^ 2 ∧ C = m + 2 * d

end

end DIMEREQ
