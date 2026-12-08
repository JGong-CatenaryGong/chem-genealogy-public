import Statements
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Landau–Zener transition (TH-000008): witnesses and nontriviality checks

Concrete instances showing that the model interface is not vacuous, that the
main theorem applies to them, that the `ℏ`- and `h`-conventions agree, that the
half-transition threshold is attained, that the sweep monotonicity is realised,
and that the closed-interval bounds of the main theorem are sharp at zero
coupling.
-/

namespace LZ

open ChemLean.Kernel

/-! ## A natural-unit witness -/

/-- Natural-unit witness with `V = α = ℏ = 1`. -/
def exampleModel : LandauZenerModel :=
  { V := 1, α := 1, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

theorem exampleModel_nonvacuous : Nonempty LandauZenerModel := ⟨exampleModel⟩

theorem exampleModel_exponent : exampleModel.exponent = 2 * Real.pi := by
  show 2 * Real.pi * (1 : ℝ) ^ 2 / (1 * |(1 : ℝ)|) = 2 * Real.pi
  norm_num

theorem exampleModel_diabaticSurvival :
    exampleModel.diabaticSurvival = Real.exp (-(2 * Real.pi)) := by
  show Real.exp (-exampleModel.exponent) = _
  rw [exampleModel_exponent]

/-- The main theorem applied to the witness: all four probabilities bounds are
strict because the coupling is nonzero. -/
theorem exampleModel_strict_bounds :
    0 < exampleModel.diabaticSurvival ∧ exampleModel.diabaticSurvival < 1 ∧
    0 < exampleModel.adiabaticSurvival ∧ exampleModel.adiabaticSurvival < 1 := by
  obtain ⟨_, _, _, hP, _, _, hA, hstrict⟩ := landauZener_transition exampleModel
  have hV : exampleModel.V ≠ 0 := by
    rw [show exampleModel.V = 1 from rfl]; norm_num
  obtain ⟨h1, h2⟩ := hstrict hV
  exact ⟨hP, h1, h2, hA⟩

/-- The card's slope `α` recovered numerically from two points of the sweep. -/
theorem exampleModel_two_point_slope :
    (exampleModel.diabaticGap 3 - exampleModel.diabaticGap 1) / (3 - 1) = 1 := by
  rw [diabaticGap_two_point_slope exampleModel (by norm_num)]
  rfl

theorem exampleModel_hasDerivAt (t : ℝ) :
    HasDerivAt exampleModel.diabaticGap 1 t := by
  have h := hasDerivAt_diabaticGap exampleModel t
  rwa [show exampleModel.α = 1 from rfl] at h

/-! ## The `h`-convention witness -/

/-- A natural-unit instance of the shared kernel physical-constants interface. -/
def unitConstants : PhysicalConstants :=
  { R := 1, F := 1, kB := 1, NA := 1, eCharge := 1, h := 1, cLight := 1
    R_pos := by norm_num, F_pos := by norm_num, kB_pos := by norm_num
    NA_pos := by norm_num, eCharge_pos := by norm_num, h_pos := by norm_num
    cLight_pos := by norm_num
    R_eq := by norm_num, F_eq := by norm_num }

/-- A model whose `ℏ` is built from the kernel Planck constant, `ℏ = h / (2 π)`. -/
noncomputable def hbarModel : LandauZenerModel :=
  { V := 1, α := 1, hbar := hbarOf unitConstants
    α_ne := by norm_num, hbar_pos := hbarOf_pos unitConstants }

theorem hbarModel_hbar : hbarModel.hbar = hbarOf unitConstants := rfl

theorem hbarModel_nonvacuous :
    Nonempty {M : LandauZenerModel // M.hbar = hbarOf unitConstants} :=
  ⟨⟨hbarModel, rfl⟩⟩

theorem hbarModel_exponent : hbarModel.exponent = 4 * Real.pi ^ 2 := by
  rw [exponent_eq_h_convention hbarModel unitConstants hbarModel_hbar]
  show 4 * Real.pi ^ 2 * (1 : ℝ) ^ 2 / (1 * |(1 : ℝ)|) = 4 * Real.pi ^ 2
  norm_num

theorem hbarModel_diabaticSurvival :
    hbarModel.diabaticSurvival = Real.exp (-(4 * Real.pi ^ 2)) := by
  show Real.exp (-hbarModel.exponent) = _
  rw [hbarModel_exponent]

/-! ## The half-transition witness -/

/-- The coupling that puts the model exactly at `P_dia = 1/2`, at `α = ℏ = 1`. -/
noncomputable def halfModel : LandauZenerModel :=
  { V := Real.sqrt (Real.log 2 / (2 * Real.pi)), α := 1, hbar := 1
    α_ne := by norm_num, hbar_pos := by norm_num }

theorem halfModel_diabaticSurvival : halfModel.diabaticSurvival = 1 / 2 := by
  have hnn : 0 ≤ Real.log 2 / (2 * Real.pi) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  refine (diabaticSurvival_eq_half_iff halfModel).mpr ?_
  show Real.sqrt (Real.log 2 / (2 * Real.pi)) ^ 2
      = 1 * |(1 : ℝ)| * Real.log 2 / (2 * Real.pi)
  rw [Real.sq_sqrt hnn]
  norm_num

theorem halfModel_adiabaticSurvival : halfModel.adiabaticSurvival = 1 / 2 := by
  show 1 - halfModel.diabaticSurvival = 1 / 2
  rw [halfModel_diabaticSurvival]
  norm_num

/-! ## Sweep monotonicity realised numerically -/

def slowSweep : LandauZenerModel :=
  { V := 1, α := 1, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

def fastSweep : LandauZenerModel :=
  { V := 1, α := 2, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

/-- Doubling the sweep slope strictly increases the diabatic survival
probability, as the monotonicity theorem predicts. -/
theorem fastSweep_more_diabatic :
    slowSweep.diabaticSurvival < fastSweep.diabaticSurvival := by
  apply diabaticSurvival_mono_slope slowSweep fastSweep rfl rfl
  · rw [show slowSweep.V = 1 from rfl]; norm_num
  · rw [show slowSweep.α = 1 from rfl, show fastSweep.α = 2 from rfl]; norm_num

/-- The corresponding exponents, confirming the direction of the inequality. -/
theorem fastSweep_exponent : fastSweep.exponent = Real.pi := by
  show 2 * Real.pi * (1 : ℝ) ^ 2 / (1 * |(2 : ℝ)|) = Real.pi
  norm_num

/-! ## Sharpness at zero coupling -/

/-- Zero-coupling model: the diabatic levels are uncoupled, so the sweep is
fully sudden. -/
def zeroCoupling : LandauZenerModel :=
  { V := 0, α := 1, hbar := 1, α_ne := by norm_num, hbar_pos := by norm_num }

theorem zeroCoupling_diabaticSurvival : zeroCoupling.diabaticSurvival = 1 :=
  (diabaticSurvival_eq_one_iff zeroCoupling).mpr rfl

theorem zeroCoupling_adiabaticSurvival : zeroCoupling.adiabaticSurvival = 0 :=
  (adiabaticSurvival_eq_zero_iff zeroCoupling).mpr rfl

/-- The closed bounds in the main theorem cannot be strengthened to open bounds
without assuming `V ≠ 0`: this witness attains both endpoints. -/
theorem zeroCoupling_sharp :
    zeroCoupling.diabaticSurvival = 1 ∧ zeroCoupling.adiabaticSurvival = 0 :=
  ⟨zeroCoupling_diabaticSurvival, zeroCoupling_adiabaticSurvival⟩

end LZ