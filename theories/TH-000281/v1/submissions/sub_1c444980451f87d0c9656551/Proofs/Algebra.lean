import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algebraic and dimensional lemmas for CHSPIN

本模块给出四次增长率多项式的因式分解与配方法，并审核卡片各方程的量纲。
-/

noncomputable section

open ChemLean.Kernel

namespace CHSPIN

/-- A positive-coefficient upward-opening quadratic factor is positive exactly
between zero and its positive upper root. -/
theorem quartic_pos_iff {C R q : ℝ} (hC : 0 < C) (hR : 0 < R) :
    0 < C * q * (R - q) ↔ 0 < q ∧ q < R := by
  constructor
  · intro h
    have hq : 0 < q := by
      by_contra hn
      have hq0 : q ≤ 0 := le_of_not_gt hn
      have hRq : 0 ≤ R - q := by linarith
      have hCq : C * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le hq0
      have := mul_nonpos_of_nonpos_of_nonneg hCq hRq
      linarith
    have hRq : 0 < R - q := by
      by_contra hn
      have hRq0 : R - q ≤ 0 := le_of_not_gt hn
      have hCq : 0 ≤ C * q := mul_nonneg hC.le hq.le
      have := mul_nonpos_of_nonneg_of_nonpos hCq hRq0
      linarith
    exact ⟨hq, sub_pos.mp hRq⟩
  · rintro ⟨hq, hqR⟩
    exact mul_pos (mul_pos hC hq) (sub_pos.mpr hqR)

/-- Factored form used to characterize the instability band. -/
theorem growthRate_band_factor (M κ a k : ℝ) (hκ : κ ≠ 0) :
    growthRate M κ a k = (M * κ) * k ^ 2 * ((-a / κ) - k ^ 2) := by
  unfold growthRate
  field_simp [hκ]
  ring

/-- Completing the square exhibits the global peak and its unique squared
wavenumber without any calculus or maximization axiom. -/
theorem growthRate_complete_square (M κ a k : ℝ) (hκ : κ ≠ 0) :
    growthRate M κ a k =
      peakGrowth M κ a - M * κ * (k ^ 2 - fastestSquared κ a) ^ 2 := by
  unfold growthRate peakGrowth fastestSquared
  field_simp [hκ]
  ring

/-- The gradient coefficient required by the equations makes $\kappa k^2$ have
the same dimension as $f''(c_0)$. -/
theorem gradientCurvature_dimension :
    gradientCoefficientDimension + squaredWavenumberDimension =
      freeEnergyDensityDimension := by
  decide

/-- With the equation-required dimension of $\kappa$, the gradient term in the
free-energy functional has energy dimension. -/
theorem gradientEnergy_dimension : gradientEnergyDimension = Dimension.energy := by
  decide

/-- The dispersion expression has inverse-time dimension. -/
theorem dispersion_dimension : dispersionDimension = Dimension.frequency := by
  decide

/-- The literal $\mathrm{J\,m}$ label on the card is not the
$\mathrm{J\,m^{-1}}$ dimension required by its equations. -/
theorem cardPrintedGradient_dimension_gap :
    cardPrintedGradientDimension ≠ gradientCoefficientDimension := by
  decide

end CHSPIN
