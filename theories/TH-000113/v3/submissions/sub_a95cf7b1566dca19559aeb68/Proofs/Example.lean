import Statements
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

namespace STAB
open ChemLean.Kernel Filter
open scoped Topology

theorem negative_expansion_example :
    ∃ (z : ThermoState) (S vol : ℝ → ℝ → ℝ) (cp : ℝ),
      alpha z vol = -1 ∧ kappa z vol = 1 ∧ cv z S = 1 ∧ cp = 2 ∧ cv z S < cp := by
  let z : ThermoState := {
    T := 1, V := 1, P := 1, U := 0, H := 1, S := 1, A := -1, G := 0
    T_pos := by norm_num
    P_pos := by norm_num
    V_pos := by norm_num }
  let F : ℝ → ℝ → ℝ := fun t v => (v*v - t*t)/2 + t*v - 3*v - t + 2
  let S : ℝ → ℝ → ℝ := fun t v => t-v+1
  let vol : ℝ → ℝ → ℝ := fun t p => 3-t-p
  have dh (x : ℝ) : HasDerivAt (fun y : ℝ => y*y/2) x x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1 <;> simp
  have ht (t : ℝ) : HasDerivAt (fun y => F y z.V) (-t) t := by
    convert (dh t).neg.add_const (-(1/2 : ℝ)) using 1
    ext x
    dsimp [F, z]
    ring
  have hv (v : ℝ) : HasDerivAt (F z.T) (v-2) v := by
    convert (((dh v).sub ((hasDerivAt_id v).const_mul 2)).add_const (1/2 : ℝ)) using 1 <;>
      first | (ext x; dsimp [F, z]; ring) | simp
  have dth : deriv (fun y => F y z.V) = fun t => -t := funext (fun t => (ht t).deriv)
  have dvo : deriv (F z.T) = fun v => v-2 := funext (fun v => (hv v).deriv)
  have sp : HasDerivAt (fun t => S t z.V) 1 z.T :=
    ((hasDerivAt_id z.T).sub_const z.V).add_const 1
  have vp : HasDerivAt (vol z.T) (-1) z.P :=
    HasDerivAt.const_sub (3-z.T) (hasDerivAt_id z.P)
  have vt : HasDerivAt (fun t => vol t z.P) (-1) z.T :=
    (HasDerivAt.const_sub 3 (hasDerivAt_id z.T)).sub_const z.P
  have hc : cv z S = 1 := by rw [cv, sp.deriv]; norm_num [z]
  have hk : kappa z vol = 1 := by rw [kappa, vp.deriv]; norm_num [z]
  have ha : alpha z vol = -1 := by rw [alpha, vt.deriv]; norm_num [z]
  have h := stable_responses z F S vol (-1) 1 2
    (Eventually.of_forall fun t => (ht t).differentiableAt)
    (Eventually.of_forall fun v => (hv v).differentiableAt)
    (by rw [dth]; exact (hasDerivAt_id z.T).neg)
    (by rw [dvo]; exact (hasDerivAt_id z.V).sub_const 2)
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun t => by rw [dth]; dsimp [S, z]; ring)
    (by norm_num [vol,z])
    (Eventually.of_forall fun p => by rw [dvo]; dsimp [vol,z]; ring)
    vp.differentiableAt vt.differentiableAt (by rw [hc, hk, ha]; norm_num [z])
  refine ⟨z, S, vol, 2, ha, hk, hc, rfl, lt_of_le_of_ne h.2.2.1 ?_⟩
  intro he
  have hz := h.2.2.2.mp he.symm
  linarith

end STAB
