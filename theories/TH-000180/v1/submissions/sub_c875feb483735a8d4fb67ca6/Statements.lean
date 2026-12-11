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
import Definitions
import Proofs.Derivative
import Proofs.Algebra
import Mathlib.Analysis.Convex.Deriv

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
