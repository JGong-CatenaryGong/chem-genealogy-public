import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace EDEN

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def electronDensity (N : ℕ) (ν : Measure Y) (ψ : X × Y → ℂ) (r : X) : ℝ :=
  (N : ℝ) * ∫ y, ‖ψ (r, y)‖ ^ 2 ∂ν

omit [MeasurableSpace X] in
theorem electronDensity_nonneg (N : ℕ) (ν : Measure Y) (ψ : X × Y → ℂ) (r : X) :
    0 ≤ electronDensity N ν ψ r :=
  mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun _ => sq_nonneg _)

theorem electronDensity_mass (N : ℕ) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ψ : X × Y → ℂ) (hL1 : Integrable (fun z => ‖ψ z‖ ^ 2) (μ.prod ν))
    (hunit : ∫ z, ‖ψ z‖ ^ 2 ∂μ.prod ν = 1) :
    ∫ r, electronDensity N ν ψ r ∂μ = (N : ℝ) := by
  simp only [electronDensity, integral_const_mul]
  rw [← integral_prod _ hL1, hunit, mul_one]

theorem local_expectation (N : ℕ) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ψ : X × Y → ℂ) (w : X → ℝ)
    (hw : Integrable (fun z => w z.1 * ‖ψ z‖ ^ 2) (μ.prod ν)) :
    ∫ r, w r * electronDensity N ν ψ r ∂μ =
      N * ∫ z, w z.1 * ‖ψ z‖ ^ 2 ∂μ.prod ν := by
  rw [integral_prod _ hw, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [electronDensity, integral_const_mul]
  ac_rfl

theorem positive_density_somewhere {N : ℕ} (hN : 0 < N)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (ψ : X × Y → ℂ)
    (hL1 : Integrable (fun z => ‖ψ z‖ ^ 2) (μ.prod ν))
    (hunit : ∫ z, ‖ψ z‖ ^ 2 ∂μ.prod ν = 1) :
    ∃ r, 0 < electronDensity N ν ψ r := by
  by_contra! hn
  have hz (r : X) : electronDensity N ν ψ r = 0 :=
    le_antisymm (hn r) (electronDensity_nonneg N ν ψ r)
  have hm := electronDensity_mass N μ ν ψ hL1 hunit
  simp_rw [hz, integral_zero] at hm
  exact (Nat.cast_ne_zero.mpr hN.ne') hm.symm

omit [MeasurableSpace X] in
theorem electronDensity_spin_sum {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype S] (N : ℕ) (ν : Measure Y) [SFinite ν] (ψ : X × (S × Y) → ℂ) (r : X)
    (hr : Integrable (fun z : S × Y => ‖ψ (r, z)‖ ^ 2) (Measure.count.prod ν)) :
    electronDensity N (Measure.count.prod ν) ψ r =
      N * ∑ s : S, ∫ y, ‖ψ (r, s, y)‖ ^ 2 ∂ν := by
  unfold electronDensity
  rw [integral_prod _ hr, integral_count]

theorem total_local_expectation (N : ℕ) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ψ : X × Y → ℂ) (w : X → ℝ) (swap : Fin N → (X × Y ≃ᵐ X × Y))
    (hperm : ∀ i, MeasurePreserving (swap i) (μ.prod ν) (μ.prod ν))
    (hexchange : ∀ i, ∀ᵐ z ∂μ.prod ν, ‖ψ (swap i z)‖ ^ 2 = ‖ψ z‖ ^ 2)
    (hw : Integrable (fun z => w z.1 * ‖ψ z‖ ^ 2) (μ.prod ν))
    (hlabels : ∀ i, Integrable (fun z => w (swap i z).1 * ‖ψ z‖ ^ 2) (μ.prod ν)) :
    ∫ z, (∑ i, w (swap i z).1) * ‖ψ z‖ ^ 2 ∂μ.prod ν =
      ∫ r, w r * electronDensity N ν ψ r ∂μ := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hlabels i), local_expectation N μ ν ψ w hw]
  have heq (i : Fin N) : ∫ z, w (swap i z).1 * ‖ψ z‖ ^ 2 ∂μ.prod ν =
      ∫ z, w z.1 * ‖ψ z‖ ^ 2 ∂μ.prod ν := by
    rw [← (hperm i).integral_comp' (fun z => w z.1 * ‖ψ z‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards [hexchange i] with z hz using congrArg (w (swap i z).1 * ·) hz.symm
  simp [heq]

theorem normalized_example (N : ℕ) :
    (∫ _z : Unit × Unit, ‖(1 : ℂ)‖ ^ 2 ∂(Measure.dirac ()).prod (Measure.dirac ())) = 1 ∧
    (∫ r : Unit, electronDensity N (Measure.dirac ()) (fun _ => (1 : ℂ)) r
      ∂Measure.dirac ()) = N := by
  constructor
  · simp
  · simp [electronDensity]

end EDEN
