/-
  Concrete non-triviality checks for TH-000218.

  TH-000218 的具体非平凡性检查。
-/
import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChemLean.KSIPT

open ChemLean.Kernel

namespace ExactKSModel

/-- A nonempty exact-model instance with globally affine energy `E(x) = -x`,
    unit positive ionization energy, and HOMO energy `-1`. -/
def linearModel : ExactKSModel where
  energy := fun x => -x
  homoEnergy := fun _ => -1
  ionizationEnergy := fun _ => 1
  GroundState := fun _ => True
  AllowedMixture := fun _ _ => True
  ExactInteractingSystem := True
  ExactKohnShamSystem := True
  ExactGroundStates := True
  UsualCoulombExternalPotential := True
  exactInteractingSystem := True.intro
  exactKohnShamSystem := True.intro
  exactGroundStates := True.intro
  usualCoulombExternalPotential := True.intro
  homo_energy := by
    intro N _ _
    simp only [neg_neg, Int.cast_sub, Int.cast_one]
    ring
  energy_ionization := by
    intro N _ _
    simp only [Int.cast_sub, Int.cast_one]
    ring
  ionizationEnergy_pos := by
    intro _ _ _
    norm_num
  energy_affine := by
    intro M δ _ _ _ _ _
    simp only [Int.cast_add, Int.cast_one]
    ring

/-- Every integer interval of `linearModel` is admissible. -/
theorem linearModel_all_admissible : ∀ M : ℤ, IntervalAdmissible linearModel M := by
  intro M
  refine ⟨True.intro, True.intro, ?_⟩
  intro _ _ _
  exact True.intro

/-- Model-instantiation check of the exact HOMO/ionization theorem. -/
theorem linearModel_ionization_check :
    -linearModel.homoEnergy 2 = linearModel.ionizationEnergy 2 ∧
      0 < linearModel.ionizationEnergy 2 := by
  exact ⟨homo_eq_ionization linearModel True.intro True.intro,
    ionization_pos linearModel True.intro True.intro⟩

/-- The packaged primary theorem yields global continuity for the concrete model. -/
theorem linearModel_global_continuity : Continuous linearModel.energy :=
  (exact_kohn_sham_package linearModel linearModel_all_admissible).2.2

/-- The packaged primary theorem yields the fractional-charge affine law for the
    concrete model at `M = 2` and `δ = 1/2`. -/
theorem linearModel_affine_check :
    linearModel.energy (((2 : ℤ) : ℝ) + (1 / 2 : ℝ)) =
      (1 - (1 / 2 : ℝ)) * linearModel.energy (2 : ℤ) +
        (1 / 2 : ℝ) * linearModel.energy ((2 + 1 : ℤ) : ℝ) := by
  exact (exact_kohn_sham_package linearModel linearModel_all_admissible).2.1
    2 (1 / 2) (by norm_num) (by norm_num)

/-- The globally affine model has no slope jump. -/
theorem linearModel_slope_jump (M : ℤ) : derivativeJump linearModel.energy M = 0 := by
  simp only [derivativeJump, rightSlope, leftSlope, linearModel,
    Int.cast_add, Int.cast_sub, Int.cast_one]
  ring

end ExactKSModel

/-- A concrete kink has derivative jump `-1` at zero: the right slope is `-2`
    and the left slope is `-1`. -/
theorem kink_slope_jump : derivativeJump kinkEnergy 0 = -1 := by
  norm_num [derivativeJump, rightSlope, leftSlope, kinkEnergy]

/-- Unequal one-sided integer-interval slopes are genuinely possible. -/
theorem kink_slope_jump_ne_zero : derivativeJump kinkEnergy 0 ≠ 0 := by
  rw [kink_slope_jump]
  norm_num

end ChemLean.KSIPT
