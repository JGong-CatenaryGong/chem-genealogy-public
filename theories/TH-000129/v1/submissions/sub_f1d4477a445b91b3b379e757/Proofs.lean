import Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Deficiency arithmetic and the complex-balance divergence identity

Two independent pieces of the deficiency-zero statement are proved here:

* the deficiency arithmetic `δ = m - ℓ - s`, including `δ = 0 ↔ m ≤ ℓ + s`;
* the divergence identity `∑_c w_c (in_c - out_c) = ∑_r (w_{t(r)} - w_{s(r)}) v_r`,
  and its corollary: a complex-balanced concentration makes the weighted total
  flux vanish, i.e. it is a stationary point of the mass-action ODE.
-/

open Finset

namespace D0T

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Deficiency arithmetic -/

/-- `δ = 0` exactly when the rank plus the number of linkage classes covers the
number of complexes. -/
theorem deficiency_eq_zero_iff (N : NetworkData) : deficiency N = 0 ↔ N.m ≤ N.ell + N.s := by
  unfold deficiency
  rw [Nat.sub_eq_zero_iff_le, Nat.sub_le_iff_le_add, Nat.add_comm N.s N.ell]

/-- The deficiency is positive exactly when the complexes outnumber `ℓ + s`. -/
theorem deficiency_pos_iff (N : NetworkData) : 0 < deficiency N ↔ N.ell + N.s < N.m := by
  rw [Nat.pos_iff_ne_zero, Ne, deficiency_eq_zero_iff, not_le]

/-- A network whose structural data saturate `s + ℓ = m` has deficiency zero. -/
theorem deficiency_zero_of_eq (N : NetworkData) (h : N.m = N.s + N.ell) : deficiency N = 0 := by
  rw [deficiency_eq_zero_iff, h, Nat.add_comm N.s N.ell]

/-- The deficiency never exceeds the number of complexes. -/
theorem deficiency_le (N : NetworkData) : deficiency N ≤ N.m := by
  unfold deficiency
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)

/-! ## Fibre sums -/

/-- Summing the fibres of the target projection recovers the total sum. -/
theorem sum_fiber_snd (R : Finset (ι × ι)) (g : ι × ι → ℝ) :
    (∑ c, (R.filter (fun r => r.2 = c)).sum (fun r => g r)) = R.sum g := by
  simpa using Finset.sum_fiberwise (s := R) (g := fun r : ι × ι => r.2) (f := g)

/-- Summing the fibres of the source projection recovers the total sum. -/
theorem sum_fiber_fst (R : Finset (ι × ι)) (g : ι × ι → ℝ) :
    (∑ c, (R.filter (fun r => r.1 = c)).sum (fun r => g r)) = R.sum g := by
  simpa using Finset.sum_fiberwise (s := R) (g := fun r : ι × ι => r.1) (f := g)

/-! ## Divergence identity -/

/-- **Discrete divergence identity**: the sum over complexes of the weighted net
flow equals the pairing of the reaction vector with `w` weighted by the rates. -/
theorem flow_divergence (N : ComplexNetwork ι) (w : ι → ℝ) (x : ι → ℝ) :
    (∑ c, w c * netFlow N x c) = weightedFlux N w x := by
  have hIn : (∑ c, w c * inFlow N x c) = N.reactions.sum (fun r => w r.2 * flowRate N x r) := by
    have hstep : ∀ c : ι, w c * inFlow N x c =
        (N.reactions.filter (fun r => r.2 = c)).sum (fun r => w r.2 * flowRate N x r) := by
      intro c
      unfold inFlow
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [hr.2]
    rw [Finset.sum_congr rfl (fun c _ => hstep c)]
    exact sum_fiber_snd N.reactions (fun r => w r.2 * flowRate N x r)
  have hOut : (∑ c, w c * outFlow N x c) = N.reactions.sum (fun r => w r.1 * flowRate N x r) := by
    have hstep : ∀ c : ι, w c * outFlow N x c =
        (N.reactions.filter (fun r => r.1 = c)).sum (fun r => w r.1 * flowRate N x r) := by
      intro c
      unfold outFlow
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [hr.2]
    rw [Finset.sum_congr rfl (fun c _ => hstep c)]
    exact sum_fiber_fst N.reactions (fun r => w r.1 * flowRate N x r)
  calc (∑ c, w c * netFlow N x c)
      = ∑ c, (w c * inFlow N x c - w c * outFlow N x c) := by
        refine Finset.sum_congr rfl ?_
        intro c _
        unfold netFlow
        ring
    _ = (∑ c, w c * inFlow N x c) - (∑ c, w c * outFlow N x c) :=
        Finset.sum_sub_distrib (s := (Finset.univ : Finset ι))
          (f := fun c => w c * inFlow N x c) (g := fun c => w c * outFlow N x c)
    _ = N.reactions.sum (fun r => w r.2 * flowRate N x r) -
        N.reactions.sum (fun r => w r.1 * flowRate N x r) := by rw [hIn, hOut]
    _ = weightedFlux N w x := by
        unfold weightedFlux
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun r _ => by ring)

/-- **Complex balance implies stationarity** at the level of the weighted flux:
if every complex has balanced in- and outflow, then the weighted total flux
vanishes — the mass-action ODE has a stationary point there. -/
theorem complex_balanced_stationary (N : ComplexNetwork ι) (w : ι → ℝ) (x : ι → ℝ)
    (hbal : ComplexBalanced N x) : weightedFlux N w x = 0 := by
  rw [← flow_divergence N w x]
  refine Finset.sum_eq_zero ?_
  intro c _
  unfold netFlow
  rw [hbal c]
  ring

/-- The weighted flux is a genuine quantity, not identically zero: for the single
reaction `A → B` with weight `w = (0, 1)` and unit concentrations it equals the
forward rate `k`. -/
theorem single_reaction_flux_eq (k : ℝ) :
    weightedFlux
      ({ reactions := {(0, 1)}
         rateLaw := fun _ => firstOrderRateLaw k } : ComplexNetwork (Fin 2))
      (fun i => (i : ℝ)) (fun _ => 1) = k := by
  unfold weightedFlux flowRate firstOrderRateLaw
  simp

end D0T
