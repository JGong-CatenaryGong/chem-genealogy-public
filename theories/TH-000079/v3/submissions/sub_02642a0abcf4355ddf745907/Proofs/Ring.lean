import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

noncomputable section
namespace HMOSPEC

open Complex
open scoped BigOperators

variable {N : ℕ} [NeZero N]

def ringHamiltonian (α β : ℝ) (v : ZMod N → ℂ) (r : ZMod N) : ℂ :=
  α * v r + β * (v (r + 1) + v (r - 1))

def ringEnergy (α β : ℝ) (k : ZMod N) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * k.val / N)

def ringCoeff (k r : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * r)

theorem ringCoeff_formula (k r : ℕ) :
    ringCoeff (k : ZMod N) (r : ZMod N) =
      (Real.sqrt N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * I * k * r / N) := by
  rw [ringCoeff, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 2
  ring

private theorem ring_pair (k : ZMod N) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) =
      2 * (Real.cos (2 * Real.pi * k.val / N) : ℂ) := by
  have hphase (t : ℤ) : ZMod.stdAddChar (t : ZMod N) =
      Complex.exp (((2 * Real.pi * (t : ℝ) / N : ℝ) : ℂ) * I) := by
    rw [ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring

  calc
    _ = ZMod.stdAddChar ((k.val : ℤ) : ZMod N) +
        ZMod.stdAddChar ((-(k.val : ℤ) : ℤ) : ZMod N) := by simp
    _ = _ := by
      rw [hphase (k.val : ℤ), hphase (-(k.val : ℤ))]
      simp only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, ofReal_neg,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos]
      push_cast
      ring

theorem ring_eigen (α β : ℝ) (k r : ZMod N) :
    ringHamiltonian α β (ringCoeff k) r = ringEnergy α β k * ringCoeff k r := by
  simp only [ringHamiltonian, ringCoeff, sub_eq_add_neg, mul_add, mul_one, mul_neg,
    AddChar.map_add_eq_mul]
  rw [ringEnergy]
  push_cast
  have h := ring_pair k
  push_cast at h
  linear_combination (β : ℂ) * (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * r) * h

theorem ring_reflection (α β : ℝ) (k : ZMod N) :
    ringEnergy α β (-k) = ringEnergy α β k := by
  have h := ring_pair (-k)
  rw [neg_neg, add_comm, ring_pair] at h
  exact congrArg (fun c : ℝ => α + 2 * β * c)
    (Complex.ofReal_injective (by linear_combination -(1/2 : ℂ) * h))

theorem ringCoeff_norm (k r : ZMod N) :
    ‖ringCoeff k r‖ = (Real.sqrt N)⁻¹ := by
  simp [ringCoeff, ZMod.stdAddChar_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem ring_normalized (k : ZMod N) : ∑ r : ZMod N, ‖ringCoeff k r‖ ^ 2 = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [ringCoeff_norm, inv_pow, Real.sq_sqrt, ZMod.card, hN]

theorem ringCoeff_ne_zero (k : ZMod N) : ringCoeff k ≠ 0 := by
  intro h
  have s := ring_normalized k
  simp [h] at s

theorem ring_resolution (r s : ZMod N) :
    ∑ k : ZMod N, ringCoeff k r * ringCoeff k (-s) = if r = s then 1 else 0 := by
  have hchar (t : ZMod N) : ∑ k : ZMod N, ZMod.stdAddChar (t * k) =
      if t = 0 then (N : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
  have hprod (k : ZMod N) :
      ringCoeff k r * ringCoeff k (-s) =
        (Real.sqrt N : ℂ)⁻¹ ^ 2 * ZMod.stdAddChar ((r - s) * k) := by
    rw [show (r-s)*k = k*r+k*(-s) by ring, AddChar.map_add_eq_mul]
    unfold ringCoeff
    ring
  simp_rw [hprod]
  rw [← Finset.mul_sum, hchar]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  by_cases h : r = s <;> simp [h, sub_eq_zero, inv_pow, hsqrt, hn]

theorem ring_complete (v : ZMod N → ℂ) (r : ZMod N) :
    ∑ k : ZMod N, ringCoeff k r * (∑ s : ZMod N, ringCoeff k (-s) * v s) = v r := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ring_resolution]
  simp

end HMOSPEC

