/-
  Auxiliary integral lemmas used to reconstruct the right interface's moment proofs.
  They live outside `Proofs/RightInterface.lean` so that the interface copy contains only
  declarations present in the accepted right artifact.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace FLTMOM

namespace Aux

open MeasureTheory Set Real

theorem integrableOn_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t / τ))) (Ioi 0) := by
  have hr : 0 < (1 / τ) := by positivity
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (0 : ℝ)) (b := 1 / τ)
    (by norm_num) (by norm_num) hr
  simpa [Real.rpow_one, Real.rpow_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

theorem integrableOn_mul_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(t / τ))) (Ioi 0) := by
  have hr : 0 < (1 / τ) := by positivity
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ)) (b := 1 / τ)
    (by norm_num) (by norm_num) hr
  simpa [Real.rpow_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

theorem integral_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(t / τ))) = τ := by
  have hr : 0 < (1 / τ) := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) (r := 1 / τ) (by norm_num) hr
  simpa [Real.rpow_one, Real.Gamma_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

theorem integral_mul_exp_neg_div_Ioi {τ : ℝ} (hτ : 0 < τ) :
    (∫ t : ℝ in Ioi 0, t * Real.exp (-(t / τ))) = τ ^ 2 := by
  have hr : 0 < (1 / τ) := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := 1 / τ) (by norm_num) hr
  have h2 : Real.Gamma (2 : ℝ) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [h2] at h
  simp only [(by norm_num : (2 : ℝ) - 1 = 1), Real.rpow_one, mul_one] at h
  have harg : (fun t : ℝ => t * Real.exp (-((1 : ℝ) / τ * t))) =
      (fun t : ℝ => t * Real.exp (-(t / τ))) := by
    funext t
    congr 1
    ring_nf
  rw [harg] at h
  have hc : (1 / (1 / τ)) ^ (2 : ℝ) = τ ^ 2 := by
    rw [Real.rpow_two]
    field_simp
  calc (∫ t : ℝ in Ioi 0, t * Real.exp (-(t / τ))) = (1 / (1 / τ)) ^ (2 : ℝ) := h
    _ = τ ^ 2 := hc

end Aux

end FLTMOM
