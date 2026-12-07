import Statements
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

namespace MLJ
open ChemLean.Kernel

theorem two_channel_example :
    let E := reactant 1 (by norm_num) (fun _ : Unit => 0)
    let u : Unit → EuclideanSpace ℂ (Fin 2) := fun _ => !₂[3/5, 4/5]
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[1,0], !₂[0,1]]
    let e : Fin 2 → ℝ := ![0,2]
    inner ℂ (u ()) (u ()) = 1 ∧ inner ℂ (v 0) (v 0) = 1 ∧
    inner ℂ (v 1) (v 1) = 1 ∧ inner ℂ (v 0) (v 1) = 0 ∧
    overlapSq (u ()) (v 0) = 9/25 ∧ overlapSq (u ()) (v 1) = 16/25 ∧
    totalRate E 1 1 1 1 e u v = Real.sqrt Real.pi * (9/25 + 16/25 * Real.exp (-1)) := by
  intro E u v e
  have h0 : inner ℂ (u ()) (v 0) = 3/5 := by
    norm_num [u,v,PiLp.inner_apply,PiLp.toLp_apply,Fin.sum_univ_two,RCLike.inner_apply,map_ofNat]
  have h1 : inner ℂ (u ()) (v 1) = 4/5 := by
    norm_num [u,v,PiLp.inner_apply,PiLp.toLp_apply,Fin.sum_univ_two,RCLike.inner_apply,map_ofNat]
  have w0 : overlapSq (u ()) (v 0) = 9/25 := by norm_num [overlapSq,h0,norm_div]
  have w1 : overlapSq (u ()) (v 1) = 16/25 := by norm_num [overlapSq,h1,norm_div]
  refine ⟨?_, ?_, ?_, ?_, w0, w1, ?_⟩
  · rw [PiLp.inner_apply]
    norm_num [u,PiLp.toLp_apply,Fin.sum_univ_two,RCLike.inner_apply,map_ofNat]
  · rw [PiLp.inner_apply]
    norm_num [v,PiLp.toLp_apply,Fin.sum_univ_two,RCLike.inner_apply,map_ofNat]
  · rw [PiLp.inner_apply]
    norm_num [v,PiLp.toLp_apply,Fin.sum_univ_two,RCLike.inner_apply,map_ofNat]
  · norm_num [v,PiLp.inner_apply,PiLp.toLp_apply,Fin.sum_univ_two,RCLike.inner_apply,map_ofNat]
  have h := state_resolved_rate 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Unit => 0) e u v
  rw [h.1]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two]
  rw [h.2.1 () 0, h.2.1 () 1, h0, h1]
  norm_num [e, norm_div]
  ring

end MLJ
