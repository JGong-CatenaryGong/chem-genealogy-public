/-
  TH-000049 — auxiliary analysis for the variational bound.

  The only analytic input is the nonnegative series
  `∑_n |c_n|² (E_n − E_0)`, whose sum is `E_φ − E_0`.  Everything here is
  derived from the explicit fields of `VAR.ExpansionModel`.
-/
import Definitions
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Module

namespace VAR

open ChemLean.Kernel

namespace ExpansionModel

/-- Every exact level lies at or above the ground level: `E_n − E_0 ≥ 0`. -/
theorem gap_nonneg {State : Type*} (M : ExpansionModel State) (n : ℕ) :
    0 ≤ M.energy n - M.energy 0 :=
  sub_nonneg.mpr (M.ground_le n)

/-- The weighted gap series `|c_n|² (E_n − E_0)` is summable for admissible `φ`. -/
theorem gap_summable {State : Type*} (M : ExpansionModel State) (φ : State)
    (hφ : M.Admissible φ) :
    Summable (fun n => M.weight φ n * (M.energy n - M.energy 0)) := by
  have h1 : Summable (fun n => M.weight φ n * M.energy n) :=
    M.expectation_summable φ hφ
  have h2 : Summable (fun n => M.weight φ n * M.energy 0) :=
    (M.norm_hasSum φ hφ).summable.mul_right (M.energy 0)
  have h3 : (fun n => M.weight φ n * (M.energy n - M.energy 0)) =
      fun n => M.weight φ n * M.energy n - M.weight φ n * M.energy 0 := by
    ext n; ring
  rw [h3]
  exact h1.sub h2

/-- Each term of the weighted gap series is nonnegative. -/
theorem gap_term_nonneg {State : Type*} (M : ExpansionModel State) (φ : State) (n : ℕ) :
    0 ≤ M.weight φ n * (M.energy n - M.energy 0) :=
  mul_nonneg (M.weight_nonneg φ n) (M.gap_nonneg n)

/-- The weighted gap series sums to `E_φ − E_0`. -/
theorem gap_tsum_eq {State : Type*} (M : ExpansionModel State) (φ : State)
    (hφ : M.Admissible φ) :
    (∑' n, M.weight φ n * (M.energy n - M.energy 0)) = M.energyExpectation φ - M.energy 0 := by
  have h1 : Summable (fun n => M.weight φ n * M.energy n) :=
    M.expectation_summable φ hφ
  have hn : HasSum (fun n => M.weight φ n) 1 := M.norm_hasSum φ hφ
  have h2 : Summable (fun n => M.weight φ n * M.energy 0) :=
    hn.summable.mul_right (M.energy 0)
  have h3 : (fun n => M.weight φ n * (M.energy n - M.energy 0)) =
      fun n => M.weight φ n * M.energy n - M.weight φ n * M.energy 0 := by
    ext n; ring
  have h4 : (fun n => M.weight φ n * M.energy 0) =
      fun n => M.energy 0 * M.weight φ n := by
    ext n; ring
  rw [h3, h1.tsum_sub h2, h4, hn.summable.tsum_mul_left (M.energy 0),
    hn.tsum_eq, M.expectation_eq φ hφ]
  simp only [weight]
  ring

end ExpansionModel

end VAR
