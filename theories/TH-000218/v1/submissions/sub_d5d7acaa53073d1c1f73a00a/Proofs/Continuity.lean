/-
  Mathematical consequences of the exact fractional-charge affine law.

  精确分数电荷仿射律的数学推论。
-/
import Definitions
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ChemLean.KSIPT

open ChemLean.Kernel
open Filter
open Set

namespace ExactKSModel

/-- Unpack the card's affine law from `IntervalAdmissible`. -/
theorem energy_affine_of_admissible (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    S.energy ((M : ℝ) + δ) =
      (1 - δ) * S.energy (M : ℝ) + δ * S.energy ((M + 1 : ℤ) : ℝ) :=
  S.energy_affine M δ hδ0 hδ1 hM.1 hM.2.1 (hM.2.2 δ hδ0 hδ1)

/-- On an admissible interval, the affine law can be written using its right slope:
    $E(M+\delta)=E(M)+\delta\,[E(M+1)-E(M)]$. -/
theorem energy_eq_add_rightSlope (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    S.energy ((M : ℝ) + δ) = S.energy (M : ℝ) + δ * rightSlope S.energy M := by
  rw [energy_affine_of_admissible S hM hδ0 hδ1]
  simp only [rightSlope, Int.cast_add, Int.cast_one]
  ring

/-- At the left endpoint the affine formula returns `E(M)`. -/
theorem energy_affine_zero (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) :
    S.energy ((M : ℝ) + 0) =
      (1 - 0) * S.energy (M : ℝ) + 0 * S.energy ((M + 1 : ℤ) : ℝ) :=
  energy_affine_of_admissible S hM (le_refl 0) zero_le_one

/-- At the right endpoint the affine formula returns `E(M+1)`. -/
theorem energy_affine_one (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) :
    S.energy ((M : ℝ) + 1) =
      (1 - 1) * S.energy (M : ℝ) + 1 * S.energy ((M + 1 : ℤ) : ℝ) :=
  energy_affine_of_admissible S hM zero_le_one (le_refl 1)

/-- The exact energy is continuous on every admissible closed integer interval.
    This is proved by identifying it there with an explicitly continuous affine
    function, not by adding continuity as a model field. -/
theorem continuousOn_energy_interval (S : ExactKSModel) {M : ℤ}
    (hM : IntervalAdmissible S M) :
    ContinuousOn S.energy (Icc (M : ℝ) ((M + 1 : ℤ) : ℝ)) := by
  let affine : ℝ → ℝ := fun x =>
    (1 - (x - (M : ℝ))) * S.energy (M : ℝ) +
      (x - (M : ℝ)) * S.energy ((M + 1 : ℤ) : ℝ)
  have haffine : Continuous affine := by
    exact (continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const |>.add
      ((continuous_id.sub continuous_const).mul continuous_const)
  apply haffine.continuousOn.congr
  intro x hx
  have hx0 : (M : ℝ) ≤ x := hx.1
  have hx1 : x ≤ (M : ℝ) + 1 := by
    simpa only [Int.cast_add, Int.cast_one] using hx.2
  have hδ0 : 0 ≤ x - (M : ℝ) := sub_nonneg.mpr hx0
  have hδ1 : x - (M : ℝ) ≤ 1 := by linarith
  have h := energy_affine_of_admissible S hM hδ0 hδ1
  have hmx : (M : ℝ) + (x - (M : ℝ)) = x := by ring
  rw [hmx] at h
  exact h

/-- If every adjacent integer interval is admissible, the exact energy is
    continuous on all of `ℝ`.  Closed unit intervals form a locally finite cover;
    continuity on each interval therefore glues to global continuity, including
    at integer endpoints where the two slopes need not agree. -/
theorem continuous_energy (S : ExactKSModel)
    (h_all : ∀ M : ℤ, IntervalAdmissible S M) : Continuous S.energy := by
  let intervals : ℤ → Set ℝ := fun M => Icc (M : ℝ) ((M + 1 : ℤ) : ℝ)
  have htop : Tendsto (fun M : ℤ => (M : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop
  have hbot0 : Tendsto (fun M : ℤ => (M : ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.mpr tendsto_id
  have hbot : Tendsto (fun M : ℤ => ((M + 1 : ℤ) : ℝ)) atBot atBot := by
    simpa only [Int.cast_add, Int.cast_one] using
      (tendsto_atBot_add_const_right atBot (1 : ℝ) hbot0)
  have hlocal : LocallyFinite intervals := by
    exact locallyFinite_Icc_of_tendsto htop hbot
  have hcover : (⋃ M : ℤ, intervals M) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨Int.floor x, Int.floor_le x, ?_⟩
    have hx := (Int.lt_floor_add_one x).le
    simpa only [intervals, Int.cast_add, Int.cast_one] using hx
  apply hlocal.continuous hcover
  · intro M
    exact isClosed_Icc
  · intro M
    exact continuousOn_energy_interval S (h_all M)

end ExactKSModel

end ChemLean.KSIPT
