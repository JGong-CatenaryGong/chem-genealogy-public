/-
Interface copy — RIGHT theory.

Source: TH-000180 "Binary Regular-Solution Free Energy and Critical Mixing Point"
(abbrev REGSOL), theory_version = 1, submission_id = sub_c875feb483735a8d4fb67ca6,
repo_commit = 7ab865b27e95b92d1115b7a06e3cf6fc7f61e7b9,
repo_path = theories/TH-000180/v1/submissions/sub_c875feb483735a8d4fb67ca6.

Verbatim concatenation of the accepted artifact's `Definitions.lean`,
`Proofs/Algebra.lean`, `Proofs/Derivative.lean`, `Statements.lean` and `Theory.lean`
(in dependency order); only the local `import` lines were hoisted to the top, no
declaration name or signature is changed and no proof is edited.
-/

import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/- ===== verbatim copy: right artifact `Definitions.lean` ===== -/
/-
# Binary regular solution: definitions

This file fixes the vocabulary of the symmetric binary regular-solution model
`REGSOL` (ChemLean theory `TH-000180`).

For one mole of a binary mixture at temperature `T` and mole fraction `x` of one
component, the molar Gibbs energy of mixing is

`g(x,T) = R T (x log x + (1 - x) log (1 - x)) + W x (1 - x)`   [J / mol],

with `R` the gas constant taken from the shared kernel record
`ChemLean.Kernel.PhysicalConstants` and `W` a constant interaction parameter in
the same units.  The composition variable is restricted to the open interval
`(0,1)`; `T` is required to be positive wherever it is used as a temperature.

The file also records the first derivative `g'`, the curvature `g''`, the upper
critical temperature `T_c = W/(2R)`, the critical composition `1/2` and the two
spinodal compositions `x_± = (1 ± sqrt(1 - T/T_c))/2`.

## Conventions

* `g` is a *molar* energy, `J mol⁻¹`; `curvature` therefore has units `J mol⁻¹`
  as well, because the differentiation variable `x` is dimensionless.
* `W` is taken to be independent of composition and temperature (regular-solution
  assumption) and is expressed in `J mol⁻¹`.
* The reference state is the pure-component standard state at the same `T`; only
  the *mixing* part of the Gibbs energy is modelled here.
-/

namespace ChemLean.REGSOL

open ChemLean.Kernel

/-- Data of the symmetric binary regular-solution model: the shared-kernel gas
constant `R > 0` together with a constant interaction parameter `W` (`J mol⁻¹`). -/
structure Model where
  /-- Gas constant and the other CODATA-style constants of the shared kernel. -/
  constants : PhysicalConstants
  /-- Composition- and temperature-independent interaction parameter `W`. -/
  W : ℝ

namespace Model

/-- The gas constant used by the model. -/
def gasConstant (M : Model) : ℝ := M.constants.R

theorem gasConstant_pos (M : Model) : 0 < M.gasConstant := M.constants.R_pos

theorem gasConstant_ne_zero (M : Model) : M.gasConstant ≠ 0 := ne_of_gt M.gasConstant_pos

/-- Twice the gas constant is nonzero (used to clear `2R` denominators). -/
theorem two_gasConstant_ne_zero (M : Model) : 2 * M.gasConstant ≠ 0 := by
  have h := M.gasConstant_pos
  positivity

end Model

/-- Ideal configurational entropy shape `x log x + (1 - x) log (1 - x)`.
It is the dimensionless factor multiplying `R T` in the entropy of random mixing. -/
noncomputable def entropyShape (x : ℝ) : ℝ :=
  x * Real.log x + (1 - x) * Real.log (1 - x)

/-- Ideal random-mixing contribution `R T (x log x + (1 - x) log (1 - x))`. -/
noncomputable def idealMixing (M : Model) (T x : ℝ) : ℝ :=
  M.constants.R * T * entropyShape x

/-- Symmetric interaction contribution `W x (1 - x)`. -/
def interactionMixing (M : Model) (x : ℝ) : ℝ :=
  M.W * (x * (1 - x))

/-- Molar Gibbs energy of mixing
`g(x,T) = R T (x log x + (1-x) log (1-x)) + W x (1-x)` in `J mol⁻¹`. -/
noncomputable def mixingGibbs (M : Model) (T x : ℝ) : ℝ :=
  idealMixing M T x + interactionMixing M x

/-- First derivative of the mixing free energy with respect to composition:
`g'(x,T) = R T (log x - log (1-x)) + W (1 - 2x)`.

On `(0,1)` this is the same as `R T log (x/(1-x)) + W (1-2x)`, since
`log x - log (1 - x) = log (x/(1-x))` there. -/
noncomputable def slope (M : Model) (T x : ℝ) : ℝ :=
  M.constants.R * T * (Real.log x - Real.log (1 - x)) + M.W * (1 - 2 * x)

/-- Curvature (second derivative with respect to composition) of the mixing free
energy: `g''(x,T) = R T / (x (1-x)) - 2 W`.  The formula is *defined* here and
*derived* in `Proofs/Derivative.lean`. -/
noncomputable def curvature (M : Model) (T x : ℝ) : ℝ :=
  M.constants.R * T / (x * (1 - x)) - 2 * M.W

/-- Upper critical temperature `T_c = W / (2 R)`. -/
noncomputable def criticalTemperature (M : Model) : ℝ :=
  M.W / (2 * M.constants.R)

/-- Critical composition `x_c = 1/2`. -/
noncomputable def criticalComposition : ℝ := 1 / 2

theorem criticalComposition_mem : criticalComposition ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num [criticalComposition]

/-- Upper spinodal composition `x_+ = (1 + sqrt(1 - T/T_c)) / 2`. -/
noncomputable def spinodalUpper (M : Model) (T : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - T / criticalTemperature M)) / 2

/-- Lower spinodal composition `x_- = (1 - sqrt(1 - T/T_c)) / 2`. -/
noncomputable def spinodalLower (M : Model) (T : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - T / criticalTemperature M)) / 2

/-- The spinodal half-width `sqrt(1 - T/T_c)`; zero exactly at `T = T_c`. -/
noncomputable def spinodalHalfWidth (M : Model) (T : ℝ) : ℝ :=
  Real.sqrt (1 - T / criticalTemperature M)

theorem spinodalUpper_eq (M : Model) (T : ℝ) :
    spinodalUpper M T = (1 + spinodalHalfWidth M T) / 2 := rfl

theorem spinodalLower_eq (M : Model) (T : ℝ) :
    spinodalLower M T = (1 - spinodalHalfWidth M T) / 2 := rfl

end ChemLean.REGSOL

/- ===== verbatim copy: right artifact `Proofs/Algebra.lean` ===== -/
/-
# Algebraic layer

Elementary facts about the curvature `g''(x,T) = RT/(x(1-x)) - 2W`: its value at
the critical composition, its minimum over composition, the exact position of
the sign change in temperature, and the two spinodal compositions as roots of
`g'' = 0` below `T_c`.

These are pure real-algebra computations (plus `Real.sqrt` bookkeeping); the
analytic input is confined to `Proofs/Derivative.lean`.
-/

namespace ChemLean.REGSOL

noncomputable section

/-! ### The elementary bound `x (1 - x) ≤ 1/4` -/

theorem mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem mul_one_sub_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < x * (1 - x) :=
  mul_pos hx.1 (by linarith [hx.2])

theorem two_R_ne_zero (M : Model) : (2 : ℝ) * M.constants.R ≠ 0 := by
  have h := M.constants.R_pos
  positivity

/-! ### Value at the critical composition -/

theorem curvature_half (M : Model) (T : ℝ) :
    curvature M T (1 / 2) = 4 * (M.constants.R * T) - 2 * M.W := by
  rw [curvature]
  have h : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
  rw [h]
  field_simp

theorem criticalTemperature_pos (M : Model) (hW : 0 < M.W) : 0 < criticalTemperature M := by
  rw [criticalTemperature]
  exact div_pos hW (by have h := M.constants.R_pos; linarith)

/-- At `T = T_c` the curvature vanishes at the critical composition `1/2`. -/
theorem curvature_at_critical (M : Model) :
    curvature M (criticalTemperature M) (1 / 2) = 0 := by
  rw [curvature_half, criticalTemperature]
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  field_simp
  ring

/-- `4 R T - 2 W` is the minimum of the curvature over composition. -/
theorem curvature_ge_four_mul (M : Model) (T : ℝ) (hT : 0 ≤ T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    4 * (M.constants.R * T) - 2 * M.W ≤ curvature M T x := by
  have hprod := mul_one_sub_pos hx
  have hle := mul_one_sub_le_quarter x
  have hRT : 0 ≤ M.constants.R * T := mul_nonneg (le_of_lt M.constants.R_pos) hT
  have hkey : M.constants.R * T / (1 / 4) ≤ M.constants.R * T / (x * (1 - x)) :=
    div_le_div_of_nonneg_left hRT hprod hle
  have h4 : M.constants.R * T / (1 / 4) = 4 * (M.constants.R * T) := by
    field_simp
  rw [curvature, ← h4]
  linarith

theorem curvature_min_at_half (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : curvature M T (1 / 2) ≤ curvature M T x := by
  rw [curvature_half]
  exact curvature_ge_four_mul M T (le_of_lt hT) hx

/-- `1/2` is the *unique* minimiser of the curvature over composition. -/
theorem curvature_lt_at_half (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ 1 / 2) :
    curvature M T (1 / 2) < curvature M T x := by
  have hprod := mul_one_sub_pos hx
  have hRT : 0 < M.constants.R * T := mul_pos M.constants.R_pos hT
  have hne' : 2 * x - 1 ≠ 0 := by
    intro h
    apply hne
    linarith
  have hsq : 0 < (2 * x - 1) ^ 2 := by
    have h := sq_pos_of_ne_zero hne'
    simpa [pow_two] using h
  have h4 : 4 * (x * (1 - x)) < 1 := by nlinarith [hsq]
  have hlt : 4 < (x * (1 - x))⁻¹ := by
    rw [← one_div, lt_div_iff₀ hprod]
    exact h4
  have hmul := mul_lt_mul_of_pos_left hlt hRT
  have hcrit : curvature M T (1 / 2) = 4 * (M.constants.R * T) - 2 * M.W := curvature_half M T
  have hx' : curvature M T x = M.constants.R * T * (x * (1 - x))⁻¹ - 2 * M.W := by
    rw [curvature, div_eq_mul_inv]
  rw [hcrit, hx']
  linarith [hmul]

/-- The curvature at `1/2` vanishes *exactly* at `T = T_c`. -/
theorem curvature_half_eq_zero_iff (M : Model) (T : ℝ) :
    curvature M T (1 / 2) = 0 ↔ T = criticalTemperature M := by
  rw [curvature_half, criticalTemperature, sub_eq_zero]
  constructor
  · intro h
    rw [eq_div_iff (two_R_ne_zero M)]
    ring_nf at h ⊢
    linarith
  · intro h
    rw [h]
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    field_simp
    ring

/-! ### Spinodal compositions -/

theorem spinodalHalfWidth_sq (M : Model) {T : ℝ}
    (h : 0 ≤ 1 - T / criticalTemperature M) :
    spinodalHalfWidth M T ^ 2 = 1 - T / criticalTemperature M := by
  rw [spinodalHalfWidth]
  exact Real.sq_sqrt h

theorem spinodalHalfWidth_mem (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) : spinodalHalfWidth M T ∈ Set.Ioo (0 : ℝ) 1 := by
  have hTc : 0 < criticalTemperature M := criticalTemperature_pos M hW
  have hratio_pos : 0 < T / criticalTemperature M := div_pos hT0 hTc
  have hratio_lt : T / criticalTemperature M < 1 := (div_lt_one hTc).mpr hT
  have hpos : 0 < 1 - T / criticalTemperature M := by linarith
  have hlt : 1 - T / criticalTemperature M < 1 := by linarith
  rw [spinodalHalfWidth]
  constructor
  · have hne : Real.sqrt (1 - T / criticalTemperature M) ≠ 0 := by
      intro hzero
      have hsq : Real.sqrt (1 - T / criticalTemperature M) ^ 2 = 0 := by rw [hzero]; ring
      rw [Real.sq_sqrt (le_of_lt hpos)] at hsq
      linarith
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
  · exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hlt)

theorem spinodal_compositions_mem (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    spinodalLower M T ∈ Set.Ioo (0 : ℝ) 1 ∧ spinodalUpper M T ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs := spinodalHalfWidth_mem M hW hT0 hT
  constructor
  · rw [spinodalLower_eq]
    constructor <;> linarith [hs.1, hs.2]
  · rw [spinodalUpper_eq]
    constructor <;> linarith [hs.1, hs.2]

theorem spinodal_order (M : Model) (T : ℝ) : spinodalLower M T ≤ spinodalUpper M T := by
  rw [spinodalLower_eq, spinodalUpper_eq, spinodalHalfWidth]
  have := Real.sqrt_nonneg (1 - T / criticalTemperature M)
  linarith

/-- The two spinodal compositions are symmetric about the critical composition. -/
theorem spinodal_symmetric (M : Model) (T : ℝ) :
    spinodalLower M T + spinodalUpper M T = 1 := by
  rw [spinodalLower_eq, spinodalUpper_eq]
  ring

/-- The complement `x (1 - x)` at either spinodal composition equals `RT/(2W)`. -/
theorem spinodal_complement (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    spinodalUpper M T * (1 - spinodalUpper M T) = M.constants.R * T / (2 * M.W) ∧
      spinodalLower M T * (1 - spinodalLower M T) = M.constants.R * T / (2 * M.W) := by
  have hTc : 0 < criticalTemperature M := criticalTemperature_pos M hW
  have hratio_lt : T / criticalTemperature M < 1 := (div_lt_one hTc).mpr hT
  have hnonneg : 0 ≤ 1 - T / criticalTemperature M := by linarith
  have hsq : spinodalHalfWidth M T ^ 2 = 1 - T / criticalTemperature M :=
    spinodalHalfWidth_sq M hnonneg
  have hkey : (1 - spinodalHalfWidth M T ^ 2) / 4 = M.constants.R * T / (2 * M.W) := by
    rw [hsq, criticalTemperature]
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    have hWne : M.W ≠ 0 := ne_of_gt hW
    field_simp
    ring
  constructor
  · rw [spinodalUpper_eq]
    have hid : (1 + spinodalHalfWidth M T) / 2 * (1 - (1 + spinodalHalfWidth M T) / 2)
        = (1 - spinodalHalfWidth M T ^ 2) / 4 := by ring
    rw [hid, hkey]
  · rw [spinodalLower_eq]
    have hid : (1 - spinodalHalfWidth M T) / 2 * (1 - (1 - spinodalHalfWidth M T) / 2)
        = (1 - spinodalHalfWidth M T ^ 2) / 4 := by ring
    rw [hid, hkey]

/-- If `x(1-x) = RT/(2W)` then the curvature vanishes at `x`. -/
theorem curvature_eq_zero_of_complement (M : Model) (hW : 0 < M.W) (hT0 : 0 < T) {x : ℝ}
    (hprod : x * (1 - x) = M.constants.R * T / (2 * M.W)) : curvature M T x = 0 := by
  have hRT : M.constants.R * T ≠ 0 := ne_of_gt (mul_pos M.constants.R_pos hT0)
  have h2W : (2 : ℝ) * M.W ≠ 0 := by
    have h := hW
    positivity
  have hden : x * (1 - x) ≠ 0 := by
    rw [hprod]
    exact div_ne_zero hRT h2W
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  rw [curvature, hprod]
  field_simp
  ring

/-- Both spinodal compositions satisfy `g'' = 0`. -/
theorem spinodal_curvature_zero (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    curvature M T (spinodalUpper M T) = 0 ∧ curvature M T (spinodalLower M T) = 0 := by
  obtain ⟨h1, h2⟩ := spinodal_complement M hW hT0 hT
  exact ⟨curvature_eq_zero_of_complement M hW hT0 h1,
         curvature_eq_zero_of_complement M hW hT0 h2⟩


/-! ### Sign of the curvature above / below `T_c`, and for `W ≤ 0` -/

theorem curvature_pos_above_critical (M : Model) (hW : 0 < M.W)
    (hT : criticalTemperature M < T) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < curvature M T x := by
  have hTc : 0 < criticalTemperature M := criticalTemperature_pos M hW
  have hTpos : 0 < T := lt_trans hTc hT
  have hprod := mul_one_sub_pos hx
  have hle := mul_one_sub_le_quarter x
  have hRT : 0 < M.constants.R * T := mul_pos M.constants.R_pos hTpos
  have hkey : M.constants.R * T / (1 / 4) ≤ M.constants.R * T / (x * (1 - x)) :=
    div_le_div_of_nonneg_left (le_of_lt hRT) hprod hle
  have h4 : 0 < 4 * (M.constants.R * T) - 2 * M.W := by
    have h4R : 0 < 4 * M.constants.R := by
      have h := M.constants.R_pos
      linarith
    have hmul : (4 * M.constants.R) * criticalTemperature M < (4 * M.constants.R) * T :=
      mul_lt_mul_of_pos_left hT h4R
    have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
    have hTc_eq : (4 * M.constants.R) * criticalTemperature M = 2 * M.W := by
      rw [criticalTemperature]
      field_simp
      ring
    rw [hTc_eq] at hmul
    nlinarith [hmul]
  have h4' : 4 * (M.constants.R * T) = M.constants.R * T / (1 / 4) := by field_simp
  have hkey' : 4 * (M.constants.R * T) ≤ M.constants.R * T / (x * (1 - x)) := by
    rw [h4']
    exact hkey
  rw [curvature]
  linarith

theorem curvature_half_neg_below_critical (M : Model) (hW : 0 < M.W) (hT : 0 < T)
    (hT' : T < criticalTemperature M) : curvature M T (1 / 2) < 0 := by
  rw [curvature_half]
  have h4R : 0 < 4 * M.constants.R := by
    have h := M.constants.R_pos
    linarith
  have hmul : (4 * M.constants.R) * T < (4 * M.constants.R) * criticalTemperature M :=
    mul_lt_mul_of_pos_left hT' h4R
  have hR : M.constants.R ≠ 0 := M.constants.R_ne_zero
  have hTc_eq : (4 * M.constants.R) * criticalTemperature M = 2 * M.W := by
    rw [criticalTemperature]
    field_simp
    ring
  rw [hTc_eq] at hmul
  nlinarith [hmul]

theorem curvature_pos_of_nonpos_interaction (M : Model) (hW : M.W ≤ 0) (hT : 0 < T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < curvature M T x := by
  have hprod := mul_one_sub_pos hx
  have hRT : 0 < M.constants.R * T := mul_pos M.constants.R_pos hT
  have hdiv : 0 < M.constants.R * T / (x * (1 - x)) := div_pos hRT hprod
  rw [curvature]
  linarith

end

end ChemLean.REGSOL

/- ===== verbatim copy: right artifact `Proofs/Derivative.lean` ===== -/
/-
# Derivative layer

Technical lemmas computing the first and second composition derivatives of
`entropyShape`, `mixingGibbs` and `slope`, plus continuity of the mixing free
energy on the open composition interval `(0,1)`.

The final result `second_deriv_eq_deriv_deriv` identifies `deriv (deriv g)`
with the explicitly recorded `curvature`, which is the analytic core of the
theory: everything else in `Statements.lean` is algebra on top of it.
-/

namespace ChemLean.REGSOL

noncomputable section

open Filter
open scoped Topology

/-- Auxiliary: `y ↦ 1 - y` has derivative `-1`. -/
theorem hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
  have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub (hasDerivAt_id x)
  have hfun : ((fun _ : ℝ => (1 : ℝ)) - id : ℝ → ℝ) = fun y => 1 - y := rfl
  rw [hfun] at h
  have hval : (0 : ℝ) - 1 = -1 := by norm_num
  rw [hval] at h
  exact h

/-- Auxiliary: `y ↦ 1 - 2y` has derivative `-2`. -/
theorem hasDerivAt_one_sub_two_mul (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h := (hasDerivAt_const (x := x) (c := (1 : ℝ))).sub hlin
  have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => 2 * y : ℝ → ℝ) = fun y => 1 - 2 * y := rfl
  rw [hfun] at h
  have hval : (0 : ℝ) - 2 = -2 := by norm_num
  rw [hval] at h
  exact h

/-! ### Continuity on `(0,1)` -/

theorem continuousAt_entropyShape {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt entropyShape x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1
  have hsubc : ContinuousAt (fun y : ℝ => 1 - y) x :=
    continuousAt_const.sub continuousAt_id
  have hleft : ContinuousAt (fun y : ℝ => y * Real.log y) x :=
    continuousAt_id.mul (Real.continuousAt_log hx0)
  have hright : ContinuousAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) x :=
    hsubc.mul ((Real.continuousAt_log h1x0).comp hsubc)
  have hsum : ContinuousAt (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y)) x :=
    hleft.add hright
  exact hsum

theorem continuousAt_interactionMixing (M : Model) (x : ℝ) :
    ContinuousAt (fun y : ℝ => interactionMixing M y) x := by
  have hbase : ContinuousAt (fun y : ℝ => y * (1 - y)) x :=
    continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
  exact hbase.const_mul M.W

theorem continuousAt_mixingGibbs (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : ContinuousAt (mixingGibbs M T) x := by
  have hid : ContinuousAt (fun y : ℝ => M.constants.R * T * entropyShape y) x :=
    (continuousAt_entropyShape hx).const_mul (M.constants.R * T)
  have hint := continuousAt_interactionMixing M x
  have hsum : ContinuousAt (fun y : ℝ =>
      M.constants.R * T * entropyShape y + M.W * (y * (1 - y))) x := hid.add hint
  exact hsum

theorem continuousOn_mixingGibbs (M : Model) (T : ℝ) :
    ContinuousOn (mixingGibbs M T) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hx => (continuousAt_mixingGibbs M T hx).continuousWithinAt

/-! ### First derivative of the entropy shape -/

theorem hasDerivAt_entropyShape {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt entropyShape (Real.log x - Real.log (1 - x)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1
  have hsub := hasDerivAt_one_sub x
  have hleft : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x := by
    have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hfun : ((id : ℝ → ℝ) * Real.log) = fun y : ℝ => y * Real.log y := rfl
    rw [hfun] at h
    have hval : (1 : ℝ) * Real.log x + id x * x⁻¹ = Real.log x + 1 := by
      rw [one_mul, id_eq, mul_inv_cancel₀ hx0]
    rw [hval] at h
    exact h
  have hright : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
      (- Real.log (1 - x) - 1) x := by
    have hc : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log h1x0) hsub
    have h := hsub.mul hc
    have hfun : ((fun y : ℝ => 1 - y) * fun y : ℝ => Real.log (1 - y))
        = fun y : ℝ => (1 - y) * Real.log (1 - y) := rfl
    rw [hfun] at h
    have hval : (-1 : ℝ) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))
        = - Real.log (1 - x) - 1 := by
      rw [← mul_assoc, mul_inv_cancel₀ h1x0]
      ring
    rw [hval] at h
    exact h
  have hsum : HasDerivAt (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y))
      ((Real.log x + 1) + (- Real.log (1 - x) - 1)) x := hleft.add hright
  have hfun : (fun y : ℝ => y * Real.log y + (1 - y) * Real.log (1 - y)) = entropyShape := rfl
  rw [hfun] at hsum
  have hval : (Real.log x + 1) + (- Real.log (1 - x) - 1) = Real.log x - Real.log (1 - x) := by
    ring
  rw [hval] at hsum
  exact hsum

/-- First derivative of the ideal mixing term. -/
theorem hasDerivAt_idealMixing (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => idealMixing M T y)
      (M.constants.R * T * (Real.log x - Real.log (1 - x))) x :=
  (hasDerivAt_entropyShape hx).const_mul (M.constants.R * T)

/-- First derivative of the interaction term. -/
theorem hasDerivAt_interactionMixing (M : Model) (x : ℝ) :
    HasDerivAt (fun y : ℝ => interactionMixing M y) (M.W * (1 - 2 * x)) x := by
  have hsub := hasDerivAt_one_sub x
  have hbase : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
    have h := (hasDerivAt_id x).mul hsub
    have hfun : ((id : ℝ → ℝ) * fun y : ℝ => 1 - y) = fun y : ℝ => y * (1 - y) := rfl
    rw [hfun] at h
    have hval : (1 : ℝ) * (1 - x) + id x * (-1) = 1 - 2 * x := by
      rw [one_mul, id_eq]
      ring
    rw [hval] at h
    exact h
  exact hbase.const_mul M.W

/-- `slope` is the composition derivative of `mixingGibbs`. -/
theorem hasDerivAt_mixingGibbs (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (mixingGibbs M T) (slope M T x) x :=
  (hasDerivAt_idealMixing M T hx).add (hasDerivAt_interactionMixing M x)

/-! ### Second derivative -/

/-- The explicit `slope` has derivative `curvature`. -/
theorem hasDerivAt_slope (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (slope M T) (curvature M T x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x0 : (1 - x) ≠ 0 := ne_of_gt h1
  have hsub := hasDerivAt_one_sub x
  have hc : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log h1x0) hsub
  have hlogdiff : HasDerivAt (fun y : ℝ => Real.log y - Real.log (1 - y))
      (x⁻¹ - (1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log hx0).sub hc
  have hterm : HasDerivAt (fun y : ℝ => M.constants.R * T * (Real.log y - Real.log (1 - y)))
      ((M.constants.R * T) * (x⁻¹ - (1 - x)⁻¹ * (-1))) x :=
    hlogdiff.const_mul (M.constants.R * T)
  have hterm2 : HasDerivAt (fun y : ℝ => M.W * (1 - 2 * y)) (M.W * (-2)) x :=
    (hasDerivAt_one_sub_two_mul x).const_mul M.W
  have hsum : HasDerivAt (fun y : ℝ =>
      M.constants.R * T * (Real.log y - Real.log (1 - y)) + M.W * (1 - 2 * y))
      ((M.constants.R * T) * (x⁻¹ - (1 - x)⁻¹ * (-1)) + M.W * (-2)) x := hterm.add hterm2
  have hval : (M.constants.R * T) * (x⁻¹ - (1 - x)⁻¹ * (-1)) + M.W * (-2)
      = curvature M T x := by
    rw [curvature]
    field_simp
    ring
  rw [hval] at hsum
  exact hsum

/-- The composition derivative of `deriv (mixingGibbs M T)` is `curvature`. -/
theorem second_deriv_eq_deriv_deriv (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (mixingGibbs M T)) x = curvature M T x := by
  have heqOn : Set.EqOn (deriv (mixingGibbs M T)) (slope M T) (Set.Ioo (0 : ℝ) 1) :=
    deriv_eqOn isOpen_Ioo (fun y hy => (hasDerivAt_mixingGibbs M T hy).hasDerivWithinAt)
  have hevent : deriv (mixingGibbs M T) =ᶠ[𝓝 x] slope M T :=
    heqOn.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
  exact ((hasDerivAt_slope M T hx).congr_of_eventuallyEq hevent).deriv

/-- The iterate form of the second derivative identity: `g''(x,T) = RT/(x(1-x)) - 2W`. -/
theorem iteratedDeriv_two_eq_curvature (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv^[2] (mixingGibbs M T)) x = curvature M T x := by
  have h : (deriv^[2] (mixingGibbs M T)) x = deriv (deriv (mixingGibbs M T)) x := rfl
  rw [h]
  exact second_deriv_eq_deriv_deriv M T hx

end

end ChemLean.REGSOL

/- ===== verbatim copy: right artifact `Statements.lean` ===== -/
/-
# Statements layer

Propositional vocabulary for the regular-solution theory together with the main
theorems of `TH-000180`.

* `IsSpinodalComposition M T x` — `x ∈ (0,1)` and `g''(x,T) = 0`.
* `StrictlyConvexMixing M T` — `g(·,T)` is strictly convex on `(0,1)`.
* `HasPositiveCurvature M T` — `g''(x,T) > 0` for every `x ∈ (0,1)`.

The main theorems assemble the analytic core (`Proofs/Derivative.lean`) and the
algebraic layer (`Proofs/Algebra.lean`) into the statements of the theory card.
-/

namespace ChemLean.REGSOL

open ChemLean.Kernel

noncomputable section

/-! ### Statement vocabulary -/

/-- `x` is a spinodal composition of the model at temperature `T`: it lies in
the open composition interval and the curvature `g''(x,T)` vanishes there. -/
def IsSpinodalComposition (M : Model) (T x : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧ curvature M T x = 0

/-- The molar Gibbs energy of mixing is strictly convex in composition on `(0,1)`. -/
def StrictlyConvexMixing (M : Model) (T : ℝ) : Prop :=
  StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (mixingGibbs M T)

/-- The curvature of the mixing free energy is strictly positive at every
composition in `(0,1)`. -/
def HasPositiveCurvature (M : Model) (T : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < curvature M T x

/-! ### Main theorems -/

/-- **Curvature formula.**  The second composition derivative of the molar Gibbs
energy of mixing is `RT/(x(1-x)) - 2W` on `(0,1)`. -/
theorem curvature_formula (M : Model) (T : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv^[2] (mixingGibbs M T)) x = curvature M T x := by
  have h : (deriv^[2] (mixingGibbs M T)) x = deriv (deriv (mixingGibbs M T)) x := rfl
  rw [h]
  exact second_deriv_eq_deriv_deriv M T hx

/-- The same identity written with the explicit rational expression. -/
theorem curvature_formula_explicit (M : Model) (T : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv^[2] (mixingGibbs M T)) x = M.constants.R * T / (x * (1 - x)) - 2 * M.W := by
  rw [curvature_formula M T hx, curvature]

/-- **Critical composition.**  `x_c = 1/2` minimises the curvature, and `4RT - 2W`
is that minimum. -/
theorem curvature_min_at_critical_composition (M : Model) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    curvature M T criticalComposition ≤ curvature M T x := by
  have h : criticalComposition = 1 / 2 := rfl
  rw [h]
  exact curvature_min_at_half M T hT hx

/-- **Critical composition, strict form.**  Away from `1/2` the curvature is
strictly larger, so `1/2` is the unique minimiser. -/
theorem curvature_strict_min_at_critical_composition (M : Model) (T : ℝ) (hT : 0 < T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ criticalComposition) :
    curvature M T criticalComposition < curvature M T x := by
  have h : criticalComposition = 1 / 2 := rfl
  rw [h] at hne ⊢
  exact curvature_lt_at_half M T hT hx hne

/-- **The upper critical temperature is exact.**  The curvature at the critical
composition vanishes precisely at `T = T_c = W/(2R)`. -/
theorem critical_temperature_exact (M : Model) (T : ℝ) :
    curvature M T criticalComposition = 0 ↔ T = criticalTemperature M := by
  have h : criticalComposition = 1 / 2 := rfl
  rw [h]
  exact curvature_half_eq_zero_iff M T

/-- **Above `T_c` the curvature is strictly positive everywhere**, and this
characterises `T > T_c` when `W > 0`. -/
theorem curvature_pos_iff_above_critical (M : Model) (hW : 0 < M.W) (T : ℝ) :
    HasPositiveCurvature M T ↔ criticalTemperature M < T := by
  constructor
  · intro h
    have hh := h (1 / 2) (by norm_num)
    rw [curvature_half] at hh
    rw [criticalTemperature]
    have h2R : (0 : ℝ) < 2 * M.constants.R := by
      have hpos := M.constants.R_pos
      linarith
    rw [div_lt_iff₀ h2R]
    nlinarith [hh]
  · intro h x hx
    exact curvature_pos_above_critical M hW h hx

/-- **Strict convexity above `T_c`.**  For `W > 0` and `T > T_c` the molar Gibbs
energy of mixing is strictly convex in composition. -/
theorem strictConvex_of_above_critical (M : Model) (hW : 0 < M.W)
    (hT : criticalTemperature M < T) : StrictlyConvexMixing M T := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo (0 : ℝ) 1) (continuousOn_mixingGibbs M T) ?_
  intro x hx
  rw [iteratedDeriv_two_eq_curvature M T hx]
  exact curvature_pos_above_critical M hW hT hx

/-- **Spinodal pair below `T_c`.**  For `W > 0` and `0 < T < T_c` the two
compositions `x_± = (1 ± sqrt(1 - T/T_c))/2` are spinodal, and they are
symmetric about the critical composition. -/
theorem spinodal_pair (M : Model) (hW : 0 < M.W) (hT0 : 0 < T)
    (hT : T < criticalTemperature M) :
    IsSpinodalComposition M T (spinodalUpper M T) ∧
      IsSpinodalComposition M T (spinodalLower M T) ∧
        spinodalLower M T + spinodalUpper M T = 1 := by
  obtain ⟨hmemLower, hmemUpper⟩ := spinodal_compositions_mem M hW hT0 hT
  obtain ⟨hzeroUpper, hzeroLower⟩ := spinodal_curvature_zero M hW hT0 hT
  exact ⟨⟨hmemUpper, hzeroUpper⟩, ⟨hmemLower, hzeroLower⟩, spinodal_symmetric M T⟩

/-- **Below `T_c` the critical composition is unstable**: the curvature at `1/2`
is negative. -/
theorem curvature_neg_at_critical_composition_below (M : Model) (hW : 0 < M.W)
    (hT : 0 < T) (hT' : T < criticalTemperature M) :
    curvature M T criticalComposition < 0 := by
  have h : criticalComposition = 1 / 2 := rfl
  rw [h]
  exact curvature_half_neg_below_critical M hW hT hT'

/-- **No demixing for `W ≤ 0`.**  If the interaction parameter is non-positive
then at every positive temperature the curvature is strictly positive on the
whole composition interval, so no spinodal composition — hence no upper critical
demixing point — exists. -/
theorem no_spinodal_of_nonpositive_interaction (M : Model) (hW : M.W ≤ 0) (T : ℝ)
    (hT : 0 < T) : ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, curvature M T x = 0 := by
  rintro ⟨x, hx, hzero⟩
  have hpos := curvature_pos_of_nonpos_interaction M hW hT hx
  rw [hzero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-! ### Concrete witness computations (non-triviality) -/

/-- Reference constants with every kernel constant set to `1`. -/
def unitConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Reference regular solution with `R = 1` and `W = 1`; then `T_c = 1/2`. -/
def unitModel : Model := ⟨unitConstants, 1⟩

theorem unitModel_criticalTemperature : criticalTemperature unitModel = 1 / 2 := by
  rw [criticalTemperature]
  norm_num [unitModel, unitConstants]

theorem unitModel_curvature_hot : curvature unitModel 1 (1 / 2) = 2 := by
  norm_num [curvature, unitModel, unitConstants]

theorem unitModel_curvature_cold : curvature unitModel (2 / 5) (1 / 2) = -(2 / 5) := by
  norm_num [curvature, unitModel, unitConstants]

theorem unitModel_spinodal_symmetric :
    spinodalLower unitModel (2 / 5) + spinodalUpper unitModel (2 / 5) = 1 :=
  spinodal_symmetric unitModel (2 / 5)

end

end ChemLean.REGSOL

/- ===== verbatim copy: right artifact `Theory.lean` ===== -/
/-
# Binary regular solution: mixing free energy and critical mixing point

**Theory `TH-000180` (`REGSOL`).**  For one mole of a binary regular solution at
temperature `T > 0` the molar Gibbs energy of mixing is

`g(x,T) = R T (x log x + (1 - x) log (1 - x)) + W x (1 - x)`   [J mol⁻¹],

with `x ∈ (0,1)` the mole fraction of one component, `R > 0` the gas constant
taken from the shared kernel record `ChemLean.Kernel.PhysicalConstants`, and `W`
a composition- and temperature-independent interaction parameter in the same
units.  Writing primes for composition derivatives, the theory proves:

1. `g''(x,T) = RT/(x(1-x)) - 2W` (`curvature_formula`).
2. `4RT - 2W` is the minimum of `g''` over composition, attained exactly at the
   critical composition `x_c = 1/2`
   (`curvature_min_at_critical_composition`, `curvature_strict_min_at_critical_composition`).
3. For `W > 0` the upper critical temperature is `T_c = W/(2R)`, in the exact
   sense that `g''(1/2,T) = 0 ↔ T = T_c` (`critical_temperature_exact`).
4. For `T > T_c` the curvature is positive at every composition, equivalently
   `T > T_c`; in that regime `g` is strictly convex in composition
   (`curvature_pos_iff_above_critical`, `strictConvex_of_above_critical`).
5. For `0 < T < T_c` the two spinodal compositions
   `x_± = (1 ± sqrt(1 - T/T_c))/2` satisfy `g'' = 0`, lie in `(0,1)`, and are
   symmetric about `1/2` (`spinodal_pair`).
6. For `W ≤ 0` the curvature is positive at every composition and every positive
   temperature, so no upper critical demixing point exists
   (`no_spinodal_of_nonpositive_interaction`).

## What is *not* claimed

The model assumes random mixing, ideal configurational entropy, a
composition- and temperature-independent `W`, and comparable molecular sizes.
It is not the Flory–Huggins polymer entropy model, and it supplies neither the
common-tangent binodal construction nor asymmetric phase diagrams.

Primary declaration: `ChemLean.REGSOL.curvature_formula`.
-/

namespace ChemLean.REGSOL

noncomputable section

open ChemLean.Kernel

/-- Assembly of the theory card: the curvature formula together with the four
critical-point statements, under the single hypothesis `W > 0` and `T > 0`. -/
theorem main (M : Model) (hW : 0 < M.W) (T : ℝ) (hT : 0 < T) :
    (HasPositiveCurvature M T ↔ criticalTemperature M < T) ∧
      (criticalTemperature M < T → StrictlyConvexMixing M T) ∧
        (T < criticalTemperature M →
          IsSpinodalComposition M T (spinodalUpper M T) ∧
            IsSpinodalComposition M T (spinodalLower M T) ∧
              spinodalLower M T + spinodalUpper M T = 1) ∧
          (T < criticalTemperature M → curvature M T criticalComposition < 0) :=
  ⟨curvature_pos_iff_above_critical M hW T,
   fun h => strictConvex_of_above_critical M hW h,
   fun h => spinodal_pair M hW hT h,
   fun h => curvature_neg_at_critical_composition_below M hW hT h⟩

/-- The same assembly for non-positive interaction parameters: no spinodal
composition exists at any positive temperature. -/
theorem main_nonpositive (M : Model) (hW : M.W ≤ 0) (T : ℝ) (hT : 0 < T) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < curvature M T x) ∧
      ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, curvature M T x = 0 :=
  ⟨fun _ hx => curvature_pos_of_nonpos_interaction M hW hT hx,
   no_spinodal_of_nonpositive_interaction M hW T hT⟩

end

end ChemLean.REGSOL
