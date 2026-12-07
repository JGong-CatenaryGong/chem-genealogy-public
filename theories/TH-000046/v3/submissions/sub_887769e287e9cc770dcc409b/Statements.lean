import Proofs.Half
import Proofs.Shape

namespace Avrami
open Filter
open scoped Topology

theorem linearization (k n t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    Real.log (-Real.log (1 - fraction k n t)) = Real.log k + n * Real.log t := by
  have surv : 1 - fraction k n t = Real.exp (-(k * t ^ n)) := by
    unfold fraction
    ring
  rw [surv, Real.log_exp, neg_neg, Real.log_mul hk.ne' (Real.rpow_pos_of_pos ht n).ne',
    Real.log_rpow ht]

theorem avrami_equation (k n : ℝ) (hk : 0 < k) (hn : 0 < n) :
    fraction k n 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ fraction k n t ∧ fraction k n t < 1) ∧
    StrictMonoOn (fraction k n) (Set.Ici 0) ∧
    Tendsto (fraction k n) atTop (𝓝 1) ∧
    0 < halfTime k n ∧
    (∀ t : ℝ, 0 ≤ t → (fraction k n t = 1/2 ↔ t = halfTime k n)) ∧
    (∀ t : ℝ, 0 < t → Real.log (-Real.log (1 - fraction k n t)) =
      Real.log k + n * Real.log t) := by
  obtain ⟨hzero, hrange, hmono, hlim⟩ := shape k n hk hn
  obtain ⟨hpos, hhalf⟩ := half_value k n hk hn
  refine ⟨hzero, hrange, hmono, hlim, hpos, ?_, fun t ht => linearization k n t hk ht⟩
  intro t ht
  constructor
  · intro h
    exact hmono.injOn ht hpos.le (h.trans hhalf.symm)
  · rintro rfl
    exact hhalf

end Avrami
