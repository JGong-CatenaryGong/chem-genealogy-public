/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000238
  version: 1
  submission_id: sub_77c86553a34e48b418a84b6a
  repo_commit: 7024a068d076e698ec71943a7ca9e204d7f57830

  Source: accepted formalization of "Preformed Dimer Mass-Action Population Model".  Import lines removed and
  the source files concatenated in dependency order, so the union compiles as
  one module.  Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Stoichiometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- ===== Definitions.lean ===== -/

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

/- ===== Statements.lean ===== -/

/-
Statements and proofs for TH-000238: Preformed Dimer Mass-Action Population
Model.

For `K > 0` and `C > 0`, the ground-state association model `2M ⇌ D` with
mass-action relation `K = d/m^2` and monomer-unit balance `C = m + 2d` has the
unique positive solution

  m = (√(1 + 8KC) - 1)/(4K),    d = K m^2 = (C - m)/2.

The monomer fraction is `m/C = 2/(1 + √(1 + 8KC))`, the dimer-unit fraction is
`2d/C = 1 - m/C`, and increasing `C` strictly decreases the monomer fraction
and strictly increases the dimer fraction.

The finalization concerns only ground-state association.  Nothing here asserts
that the dimer emits light, and no excited-state or diffusion-dependent
species is represented.
-/

set_option linter.unusedVariables false

namespace DIMEREQ

open ChemLean.Kernel

noncomputable section

/-! ## The square-root discriminant and the equilibrium root -/

/-- For positive `K` and `C`, the discriminant square root is positive. -/
theorem discriminantSqrt_pos {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < discriminantSqrt K C := by
  unfold discriminantSqrt
  apply Real.sqrt_pos.mpr
  have hKC : 0 < K * C := mul_pos hK hC
  nlinarith

/-- For positive `K` and `C`, the discriminant square root is greater than
one, because `1 + 8KC > 1`. -/
theorem one_lt_discriminantSqrt {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    1 < discriminantSqrt K C := by
  unfold discriminantSqrt
  have hKC : 0 < K * C := mul_pos hK hC
  have hgt : (1 : ℝ) < 1 + 8 * K * C := by nlinarith
  have hsqrt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hgt
  simpa using hsqrt

/-- The explicit equilibrium monomer concentration is positive. -/
theorem monomerConc_pos {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < monomerConc K C := by
  unfold monomerConc
  have hs : 1 < discriminantSqrt K C := one_lt_discriminantSqrt hK hC
  have hnum : 0 < discriminantSqrt K C - 1 := by linarith
  have hden : 0 < 4 * K := by positivity
  exact div_pos hnum hden

/-- The explicit monomer concentration satisfies the mass-action quadratic
`2K m^2 + m - C = 0`. -/
theorem monomerConc_quadratic {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    2 * K * (monomerConc K C) ^ 2 + monomerConc K C - C = 0 := by
  unfold monomerConc
  set s := discriminantSqrt K C with hsdef
  have hs2 : s ^ 2 = 1 + 8 * K * C := by
    rw [hsdef, discriminantSqrt]
    exact Real.sq_sqrt (by
      have hKC : 0 < K * C := mul_pos hK hC
      nlinarith)
  have h4K : 4 * K ≠ 0 := by positivity
  field_simp [h4K]
  nlinarith [hs2]

/-- The explicit dimer concentration is positive. -/
theorem dimerConc_pos {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    0 < dimerConc K C := by
  unfold dimerConc
  exact mul_pos hK (pow_pos (monomerConc_pos hK hC) 2)

/-- The dimer concentration also equals `(C - m)/2`. -/
theorem dimerConc_eq_half {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    dimerConc K C = (C - monomerConc K C) / 2 := by
  have hq := monomerConc_quadratic hK hC
  unfold dimerConc
  linarith

/-- Both forms of the dimer concentration: `d = K m^2` and
`d = (C - m)/2`. -/
theorem dimerConc_formula {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    dimerConc K C = K * (monomerConc K C) ^ 2 ∧
      dimerConc K C = (C - monomerConc K C) / 2 := by
  exact ⟨rfl, dimerConc_eq_half hK hC⟩

/-- The explicit equilibrium concentrations satisfy the monomer-unit balance
`C = m + 2d`. -/
theorem equilibrium_equation_C {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    C = monomerConc K C + 2 * dimerConc K C := by
  have hq := monomerConc_quadratic hK hC
  unfold dimerConc
  linarith

/-- The explicit equilibrium concentrations satisfy the mass-action relation
`K = d/m^2`. -/
theorem equilibrium_equation_K {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    K = dimerConc K C / (monomerConc K C) ^ 2 := by
  have hmne : monomerConc K C ≠ 0 := ne_of_gt (monomerConc_pos hK hC)
  unfold dimerConc
  field_simp [hmne]

/-- The explicit concentrations are a positive mass-action equilibrium. -/
theorem positive_equilibrium_exists {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    IsPositiveEquilibrium K C (monomerConc K C) (dimerConc K C) := by
  refine ⟨monomerConc_pos hK hC, dimerConc_pos hK hC, ?_, ?_⟩
  · exact equilibrium_equation_K hK hC
  · exact equilibrium_equation_C hK hC

/-- Uniqueness of the positive mass-action equilibrium: every positive solution
of `K = d/m^2` and `C = m + 2d` equals the explicit root. -/
theorem unique_positive_equilibrium {K C m d : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h : IsPositiveEquilibrium K C m d) :
    m = monomerConc K C ∧ d = dimerConc K C := by
  rcases h with ⟨hm, hd, hKrel, hCrel⟩
  have hKmul : K * m ^ 2 = d := by
    have hm2 : m ^ 2 ≠ 0 := by positivity
    rw [hKrel]
    field_simp [hm2]
  have hq : 2 * K * m ^ 2 + m - C = 0 := by
    rw [hCrel]
    linarith [hKmul]
  have hq0 := monomerConc_quadratic hK hC
  set m0 := monomerConc K C with hm0def
  have hsub : 2 * K * m ^ 2 + m = 2 * K * m0 ^ 2 + m0 := by
    linarith [hq, hq0]
  have hfac : (m - m0) * (2 * K * (m + m0) + 1) = 0 := by
    calc
      (m - m0) * (2 * K * (m + m0) + 1)
          = 2 * K * m ^ 2 + m - (2 * K * m0 ^ 2 + m0) := by ring
      _ = 0 := by linarith
  have hm0pos : 0 < m0 := monomerConc_pos hK hC
  have hsum : 0 < m + m0 := by linarith
  have hprod : 0 < K * (m + m0) := mul_pos hK hsum
  have hfacpos : 0 < 2 * K * (m + m0) + 1 := by nlinarith
  have hm_eq : m = m0 := by
    have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hfacpos)
    linarith
  have hd_eq : d = dimerConc K C := by
    rw [← hKmul, hm_eq]
    rfl
  exact ⟨hm_eq, hd_eq⟩

/-- Combined existence and uniqueness characterization of the unique positive
solution of the mass-action model. -/
theorem equilibrium_characterization {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    IsPositiveEquilibrium K C (monomerConc K C) (dimerConc K C) ∧
      (∀ m d : ℝ, IsPositiveEquilibrium K C m d →
        m = monomerConc K C ∧ d = dimerConc K C) ∧
      dimerConc K C = (C - monomerConc K C) / 2 := by
  refine ⟨positive_equilibrium_exists hK hC, ?_, dimerConc_eq_half hK hC⟩
  intro m d h
  exact unique_positive_equilibrium hK hC h

/-! ## Fraction formulas -/

/-- The monomer fraction equals `2/(1 + √(1 + 8KC))`. -/
theorem monomerFraction_eq {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    monomerFraction K C = 2 / (1 + discriminantSqrt K C) := by
  unfold monomerFraction monomerConc
  set s := discriminantSqrt K C with hsdef
  have hs2 : s ^ 2 = 1 + 8 * K * C := by
    rw [hsdef, discriminantSqrt]
    exact Real.sq_sqrt (by
      have hKC : 0 < K * C := mul_pos hK hC
      nlinarith)
  have h4K : 4 * K ≠ 0 := by positivity
  have hCne : C ≠ 0 := ne_of_gt hC
  have hs1 : 1 + s ≠ 0 := by
    have hs : 1 < s := one_lt_discriminantSqrt hK hC
    linarith
  field_simp [h4K, hCne, hs1]
  nlinarith [hs2]

/-- The dimer-unit fraction satisfies `2d/C = 1 - m/C`. -/
theorem dimerFraction_eq {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    dimerFraction K C = 1 - monomerFraction K C := by
  unfold dimerFraction
  rw [dimerConc_eq_half hK hC, monomerFraction]
  have hCne : C ≠ 0 := ne_of_gt hC
  field_simp [hCne]

/-! ## Strict monotonicity in total concentration -/

/-- Increasing the total monomer-unit concentration strictly decreases the
monomer fraction. -/
theorem monomerFraction_lt_of_lt {K C₁ C₂ : ℝ} (hK : 0 < K) (hC₁ : 0 < C₁)
    (hC₁C₂ : C₁ < C₂) :
    monomerFraction K C₂ < monomerFraction K C₁ := by
  have hC₂ : 0 < C₂ := lt_trans hC₁ hC₁C₂
  rw [monomerFraction_eq hK hC₂, monomerFraction_eq hK hC₁]
  simp only [discriminantSqrt]
  have harg₁ : 0 ≤ 1 + 8 * K * C₁ := by
    have hKC : 0 < K * C₁ := mul_pos hK hC₁
    nlinarith
  have hKCdiff : 0 < K * (C₂ - C₁) := mul_pos hK (by linarith)
  have harg : 1 + 8 * K * C₁ < 1 + 8 * K * C₂ := by nlinarith
  have hs : Real.sqrt (1 + 8 * K * C₁) < Real.sqrt (1 + 8 * K * C₂) :=
    Real.sqrt_lt_sqrt harg₁ harg
  have hden₁ : 0 < 1 + Real.sqrt (1 + 8 * K * C₁) := by positivity
  have hden₂ : 0 < 1 + Real.sqrt (1 + 8 * K * C₂) := by positivity
  rw [div_lt_div_iff₀ hden₂ hden₁]
  linarith

/-- Increasing the total monomer-unit concentration strictly increases the
dimer-unit fraction. -/
theorem dimerFraction_lt_of_lt {K C₁ C₂ : ℝ} (hK : 0 < K) (hC₁ : 0 < C₁)
    (hC₁C₂ : C₁ < C₂) :
    dimerFraction K C₁ < dimerFraction K C₂ := by
  have hC₂ : 0 < C₂ := lt_trans hC₁ hC₁C₂
  rw [dimerFraction_eq hK hC₁, dimerFraction_eq hK hC₂]
  have hmono := monomerFraction_lt_of_lt hK hC₁ hC₁C₂
  linarith

/-- On the positive concentration domain, the monomer fraction is strictly
antitone. -/
theorem monomerFraction_strictAntiOn {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (fun C => monomerFraction K C) (Set.Ioi 0) := by
  intro C₁ hC₁ C₂ _ hC₁C₂
  exact monomerFraction_lt_of_lt hK hC₁ hC₁C₂

/-- On the positive concentration domain, the dimer-unit fraction is strictly
monotone. -/
theorem dimerFraction_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (fun C => dimerFraction K C) (Set.Ioi 0) := by
  intro C₁ hC₁ C₂ _ hC₁C₂
  exact dimerFraction_lt_of_lt hK hC₁ hC₁C₂

/-! ## Stoichiometric consistency with `2M ⇌ D` -/

/-- Under the reaction `2M ⇌ D`, the total number of monomer units
`n_M + 2n_D` is unchanged by an arbitrary reaction extent. -/
theorem monomerUnits_amountAt_conserved (n₀ : Species → ℝ) (ξ : ℝ) :
    monomerUnitCount Species.monomer *
        (associationStoichiometry.amountAt n₀ ξ Species.monomer) +
      monomerUnitCount Species.dimer *
        (associationStoichiometry.amountAt n₀ ξ Species.dimer) =
    monomerUnitCount Species.monomer * n₀ Species.monomer +
      monomerUnitCount Species.dimer * n₀ Species.dimer := by
  simp [associationStoichiometry, monomerUnitCount,
    ChemLean.Kernel.ReactionStoichiometry.amountAt]
  ring

end

end DIMEREQ

/- ===== Proofs/Witness.lean ===== -/

/-
Concrete non-vacuity witnesses for TH-000238.

The association constant is fixed at `K = 1`.  At `C = 1` the discriminant
square root is `3`, so the unique positive equilibrium is `m = 1/2`,
`d = 1/4`, with monomer and dimer-unit fractions both `1/2`.  At `C = 3` the
discriminant square root is `5`, so `m = 1`, `d = 1`, with fractions `1/3` and
`2/3`.  These exact values check the closed-form solution, the fraction
formulas, and the strict monotonicity conclusions of the main theorem.
-/

namespace DIMEREQ

noncomputable section

/-- At `K = 1` and `C = 1`, the equilibrium monomer concentration is `1/2`. -/
theorem witness_monomerConc_one : monomerConc 1 1 = 1 / 2 := by
  norm_num [monomerConc, discriminantSqrt]

/-- At `K = 1` and `C = 1`, the equilibrium dimer concentration is `1/4`. -/
theorem witness_dimerConc_one : dimerConc 1 1 = 1 / 4 := by
  norm_num [dimerConc, monomerConc, discriminantSqrt]

/-- At `K = 1` and `C = 3`, the equilibrium monomer concentration is `1`. -/
theorem witness_monomerConc_three : monomerConc 1 3 = 1 := by
  norm_num [monomerConc, discriminantSqrt]

/-- At `K = 1` and `C = 3`, the equilibrium dimer concentration is `1`. -/
theorem witness_dimerConc_three : dimerConc 1 3 = 1 := by
  norm_num [dimerConc, monomerConc, discriminantSqrt]

/-- Exact values of the concentrations, fractions, and strict monotonicity
change between `C = 1` and `C = 3` at `K = 1`. -/
theorem witness_values :
    monomerConc 1 1 = 1 / 2 ∧
    dimerConc 1 1 = 1 / 4 ∧
    monomerFraction 1 1 = 1 / 2 ∧
    dimerFraction 1 1 = 1 / 2 ∧
    monomerConc 1 3 = 1 ∧
    dimerConc 1 3 = 1 ∧
    monomerFraction 1 3 = 1 / 3 ∧
    dimerFraction 1 3 = 2 / 3 ∧
    monomerFraction 1 3 < monomerFraction 1 1 ∧
    dimerFraction 1 1 < dimerFraction 1 3 := by
  norm_num [monomerConc, dimerConc, monomerFraction, dimerFraction, discriminantSqrt]

/-- The concrete positive equilibrium `(m, d) = (1/2, 1/4)` at `K = 1` and
`C = 1`. -/
theorem witness_equilibrium : IsPositiveEquilibrium 1 1 (1 / 2) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · norm_num

/-- Direct instance of `equilibrium_characterization` at `K = 1`, `C = 1`:
the explicit pair `(1/2, 1/4)` is a positive equilibrium and is the unique
positive equilibrium for those parameters. -/
theorem witness_main_theorem_instance :
    IsPositiveEquilibrium 1 1 (1 / 2) (1 / 4) ∧
      (∀ m d : ℝ, IsPositiveEquilibrium 1 1 m d →
        m = 1 / 2 ∧ d = 1 / 4) := by
  have h := equilibrium_characterization (K := 1) (C := 1) (by norm_num) (by norm_num)
  rw [witness_monomerConc_one, witness_dimerConc_one] at h
  exact ⟨h.1, h.2.1⟩

/-- The concrete pair `(m, d) = (1, 1)` at `K = 1`, `C = 3` is a positive
equilibrium. -/
theorem witness_equilibrium_three : IsPositiveEquilibrium 1 3 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · norm_num

end

end DIMEREQ
