/-
  Right interface copy — theory TH-000097, version 3, submission sub_942b2cd465a42e6f0099858c.
  Declaration names and signatures are those of the accepted artifact; proofs are reproduced
  here against the pinned toolchain (kernel-1.0.0, leanprover/lean4:v4.36.0, Mathlib v4.36.0).
-/
import ChemLean.Kernel.Units
import Proofs.RightAux
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace FLTMOM

open ChemLean.Kernel Real MeasureTheory Set

structure MultiexponentialDecay (n : ℕ) where
  a : Fin n → ℝ
  τ : Fin n → ℝ
  ha : ∀ i, 0 ≤ a i
  hτ : ∀ i, 0 < τ i
  hA : 0 < ∑ i, a i

namespace MultiexponentialDecay

variable {n : ℕ}

noncomputable def intensity (M : MultiexponentialDecay n) (t : ℝ) : ℝ :=
  ∑ i, M.a i * Real.exp (-(t / M.τ i))

noncomputable def totalAmplitude (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i

noncomputable def firstMoment (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i * M.τ i

noncomputable def secondMoment (M : MultiexponentialDecay n) : ℝ := ∑ i, M.a i * (M.τ i) ^ 2

noncomputable def tauA (M : MultiexponentialDecay n) : ℝ := M.firstMoment / M.totalAmplitude

noncomputable def tauI (M : MultiexponentialDecay n) : ℝ :=
  (∫ t : ℝ in Ioi 0, t * M.intensity t) / (∫ t : ℝ in Ioi 0, M.intensity t)

noncomputable def weightVariance (M : MultiexponentialDecay n) : ℝ :=
  ∑ i, (M.a i / M.totalAmplitude) * (M.τ i - M.tauA) ^ 2

def UniformLifetime (M : MultiexponentialDecay n) : Prop :=
  ∀ i j, M.a i > 0 → M.a j > 0 → M.τ i = M.τ j

end MultiexponentialDecay

def lifetimeDimension : Dimension := Dimension.time

def decayRateDimension : Dimension := -Dimension.time

theorem decayRateDimension_eq_frequency : decayRateDimension = Dimension.frequency := by
  decide

theorem lifetimeDimension_eq_time : lifetimeDimension = Dimension.time := rfl

namespace MultiexponentialDecay

variable {n : ℕ}

noncomputable def tauAQuantity (M : MultiexponentialDecay n) : Quantity Dimension.time := ⟨M.tauA⟩

noncomputable def tauIQuantity (M : MultiexponentialDecay n) : Quantity Dimension.time := ⟨M.tauI⟩

theorem tauAQuantity_val (M : MultiexponentialDecay n) : (tauAQuantity M).val = M.tauA := rfl

theorem tauIQuantity_val (M : MultiexponentialDecay n) : (tauIQuantity M).val = M.tauI := rfl

noncomputable def tauAInSeconds (M : MultiexponentialDecay n) : ℝ :=
  SIUnit.second.valueIn (tauAQuantity M)

theorem tauAInSeconds_eq (M : MultiexponentialDecay n) : tauAInSeconds M = M.tauA := by
  unfold tauAInSeconds SIUnit.valueIn
  rw [tauAQuantity_val]
  simp [SIUnit.second]

/-! ## Moments, closed form, ordering -/

theorem integral_intensity (M : MultiexponentialDecay n) :
    ∫ t : ℝ in Ioi 0, M.intensity t = ∑ i, M.a i * M.τ i := by
  unfold intensity
  rw [show (fun t : ℝ => ∑ i, M.a i * Real.exp (-(t / M.τ i))) =
      (fun t : ℝ => ∑ i ∈ (Finset.univ : Finset (Fin n)), M.a i * Real.exp (-(t / M.τ i)))
      by simp]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [integral_const_mul, Aux.integral_exp_neg_div_Ioi (M.hτ i)])
  · intro i _
    exact (Aux.integrableOn_exp_neg_div_Ioi (M.hτ i)).const_mul (M.a i)

theorem integral_mul_intensity (M : MultiexponentialDecay n) :
    ∫ t : ℝ in Ioi 0, t * M.intensity t = ∑ i, M.a i * (M.τ i) ^ 2 := by
  unfold intensity
  rw [show (fun t : ℝ => t * ∑ i, M.a i * Real.exp (-(t / M.τ i))) =
      (fun t : ℝ => ∑ i ∈ (Finset.univ : Finset (Fin n)),
        M.a i * (t * Real.exp (-(t / M.τ i)))) by
    funext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => by
      rw [integral_const_mul, Aux.integral_mul_exp_neg_div_Ioi (M.hτ i)])
  · intro i _
    exact (Aux.integrableOn_mul_exp_neg_div_Ioi (M.hτ i)).const_mul (M.a i)

theorem exists_pos_amplitude (M : MultiexponentialDecay n) : ∃ i, M.a i > 0 := by
  by_contra h
  push_neg at h
  have hle : ∑ i, M.a i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  linarith [M.hA]

theorem totalAmplitude_pos (M : MultiexponentialDecay n) : 0 < M.totalAmplitude := M.hA

theorem totalAmplitude_ne_zero (M : MultiexponentialDecay n) : M.totalAmplitude ≠ 0 :=
  ne_of_gt M.totalAmplitude_pos

theorem firstMoment_pos (M : MultiexponentialDecay n) : 0 < M.firstMoment := by
  obtain ⟨i0, hi0⟩ := M.exists_pos_amplitude
  unfold firstMoment
  exact Finset.sum_pos' (fun i _ => mul_nonneg (M.ha i) (le_of_lt (M.hτ i)))
    ⟨i0, Finset.mem_univ _, mul_pos hi0 (M.hτ i0)⟩

theorem secondMoment_pos (M : MultiexponentialDecay n) : 0 < M.secondMoment := by
  obtain ⟨i0, hi0⟩ := M.exists_pos_amplitude
  unfold secondMoment
  exact Finset.sum_pos' (fun i _ => mul_nonneg (M.ha i) (sq_nonneg _))
    ⟨i0, Finset.mem_univ _, mul_pos hi0 (pow_pos (M.hτ i0) 2)⟩

theorem tauI_eq_closed_form (M : MultiexponentialDecay n) :
    M.tauI = M.secondMoment / M.firstMoment := by
  unfold tauI
  rw [integral_mul_intensity, integral_intensity]
  rfl

theorem weighted_cauchy_schwarz (M : MultiexponentialDecay n) :
    M.firstMoment ^ 2 ≤ M.totalAmplitude * M.secondMoment := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (M.a i)) (fun i => Real.sqrt (M.a i) * M.τ i)
  have h1 : (∑ i, Real.sqrt (M.a i) * (Real.sqrt (M.a i) * M.τ i)) =
      ∑ i, M.a i * M.τ i := by
    exact Finset.sum_congr rfl (fun i _ => by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (M.ha i)])
  have h2 : (∑ i, (Real.sqrt (M.a i)) ^ 2) = ∑ i, M.a i := by
    exact Finset.sum_congr rfl (fun i _ => by rw [Real.sq_sqrt (M.ha i)])
  have h3 : (∑ i, (Real.sqrt (M.a i) * M.τ i) ^ 2) =
      ∑ i, M.a i * (M.τ i) ^ 2 := by
    exact Finset.sum_congr rfl (fun i _ => by
      rw [mul_pow, Real.sq_sqrt (M.ha i)])
  rw [h1, h2, h3] at h
  simpa [firstMoment, totalAmplitude, secondMoment] using h

theorem tauA_le_tauI (M : MultiexponentialDecay n) : M.tauA ≤ M.tauI := by
  have hA := M.hA
  have hF := M.firstMoment_pos
  rw [tauA, tauI_eq_closed_form]
  rw [div_le_div_iff₀ M.totalAmplitude_pos hF]
  nlinarith [M.weighted_cauchy_schwarz]

end MultiexponentialDecay

end FLTMOM
