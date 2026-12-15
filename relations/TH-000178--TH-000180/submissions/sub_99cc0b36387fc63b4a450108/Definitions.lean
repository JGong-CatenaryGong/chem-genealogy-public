import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bridge layer: ACT normal form and the regular-solution component activity

This file fixes the vocabulary shared by the two accepted theories before any
relation is proved:

* `ACTNormalForm` is the **shape** of the chemical-potential decomposition
  `μ = μ° + R T log a` that `ACT.chemicalPotential_eq_standard_add_log_activity`
  proves for a pure gas on the positive pressure half-line;
* `componentChemicalPotential` is the partial molar Gibbs energy
  `g + (1-x) g'` of the `ChemLean.REGSOL` molar Gibbs energy of mixing, i.e. the
  Gibbs–Duhem construction of the component-1 chemical potential;
* `componentActivity` is the activity `a₁ = x exp(W (1-x)^2 / (R T))` obtained by
  rewriting that chemical potential in the ACT normal form, and
  `logActivitySlope` records the composition derivative of `log a₁`;
* `ActivityBridge` packages the three bridge obligations (positivity, normal
  form, logarithmic derivative) as a structure whose fields are **proved** in
  `Statements.lean`, so the bridge introduces no assumption;
* `BridgePremise`/`BridgePremiseId` name the bridge premises used by the report.

Units are the coherent-SI numerical values of both theories: `g`, `W`, `R T` in
`J mol^-1`, `x` dimensionless, `R > 0` from `ChemLean.Kernel.PhysicalConstants`.
-/

namespace ChemRelation

open ChemLean.Kernel
open ChemLean.REGSOL

noncomputable section

/-! ## The ACT normal form and its regular-solution instance -/

/-- The ACT chemical-potential normal form on a domain `s`:
`μ x = μ° + R T log (a x)` for every `x ∈ s`, with the same `R` and `T` that the
gas-phase theory carries. -/
def ACTNormalForm (s : Set ℝ) (R T μ0 : ℝ) (μ a : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, μ x = μ0 + R * T * Real.log (a x)

/-- Component-1 chemical potential of the regular solution as the partial molar
Gibbs energy `g + (1-x) g'` (Gibbs–Duhem construction). -/
def componentChemicalPotential (M : Model) (T : ℝ) : ℝ → ℝ :=
  fun x => mixingGibbs M T x + (1 - x) * ChemLean.REGSOL.slope M T x

/-- Component-1 activity obtained by solving the ACT normal form for `a`:
`a₁ = x exp(W (1-x)^2 / (R T))`. -/
def componentActivity (M : Model) (T : ℝ) : ℝ → ℝ :=
  fun x => x * Real.exp (M.W * (1 - x) ^ 2 / (M.constants.R * T))

/-- The logarithm of the component-1 activity in additive form,
`log a₁ = log x + W (1-x)^2 / (R T)`. -/
def logComponentActivity (M : Model) (T : ℝ) : ℝ → ℝ :=
  fun x => Real.log x + M.W * (1 - x) ^ 2 / (M.constants.R * T)

/-- The composition derivative of `log a₁`,
`d/dx log a₁ = 1/x - 2 W (1-x) / (R T)`. -/
def logActivitySlope (M : Model) (T : ℝ) (x : ℝ) : ℝ :=
  1 / x - 2 * M.W * (1 - x) / (M.constants.R * T)

/-! ## Bridge structure -/

/-- The bridge obligations connecting `ChemLean.REGSOL` to the ACT normal form.
Every field is a proposition and every field is proved in `Statements.lean`
(`activityBridge`), so inhabiting this structure adds no hypothesis to the
relation. -/
structure ActivityBridge (M : Model) (T : ℝ) : Prop where
  /-- The constructed component activity is strictly positive on `(0,1)`. -/
  activity_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < componentActivity M T x
  /-- The component chemical potential has the ACT shape with `μ° = 0`
  (pure-component, mixing-only standard state). -/
  normal_form : ACTNormalForm (Set.Ioo (0 : ℝ) 1) M.constants.R T 0
    (componentChemicalPotential M T) (componentActivity M T)
  /-- The composition derivative of `log a₁` is the recorded slope. -/
  log_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    HasDerivAt (fun y => Real.log (componentActivity M T y)) (logActivitySlope M T x) x

/-! ## Named bridge premises -/

/-- Identifiers of the bridge premises listed in `report.json`. -/
inductive BridgePremiseId where
  /-- `B1`: component chemical potential = partial molar Gibbs energy. -/
  | partialMolar
  /-- `B2`: `g + (1-x) g' = R T log x + W (1-x)^2`. -/
  | potentialReduction
  /-- `B3`: `a₁ = x exp(W (1-x)^2/(R T))` is positive and yields the normal form. -/
  | activityNormalForm
  /-- `B4`: both sides use the same positive gas constant of `kernel-1.0.0`. -/
  | sharedGasConstant
  /-- `B5`: pure-component standard state and composition as independent variable. -/
  | standardStateConvention
  deriving DecidableEq, Repr

/-- Lean content of the bridge premises.  `B1` and `B5` are definitional
conventions (their content is the *definition* of `componentChemicalPotential`
and of the standard state), while `B2`, `B3`, `B4` are propositions proved in
`Statements.lean` and therefore `discharged`. -/
def bridgePremise : BridgePremiseId → Prop
  | .partialMolar => ∀ (M : Model) (T x : ℝ), 0 < T → x ∈ Set.Ioo (0 : ℝ) 1 →
      componentChemicalPotential M T x = mixingGibbs M T x + (1 - x) * ChemLean.REGSOL.slope M T x
  | .potentialReduction => ∀ (M : Model) (T x : ℝ), 0 < T → x ∈ Set.Ioo (0 : ℝ) 1 →
      componentChemicalPotential M T x = M.constants.R * T * Real.log x + M.W * (1 - x) ^ 2
  | .activityNormalForm => ∀ (M : Model) (T : ℝ), 0 < T →
      ACTNormalForm (Set.Ioo (0 : ℝ) 1) M.constants.R T 0
        (componentChemicalPotential M T) (componentActivity M T)
  | .sharedGasConstant => ∀ (M : Model), 0 < M.constants.R
  | .standardStateConvention => ∀ (M : Model) (T : ℝ), 0 < T →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, componentChemicalPotential M T x = 0 + M.constants.R * T *
        Real.log (componentActivity M T x)) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < componentActivity M T x)

end

end ChemRelation