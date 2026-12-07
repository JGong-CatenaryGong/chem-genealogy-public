import Definitions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace EHT
open ChemLean.Kernel

theorem two_orbital_example :
    let χ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[1, 0], !₂[3 / 5, 4 / 5]]
    let S := overlap χ
    let I : Fin 2 → Quantity Dimension.energy := fun _ => ⟨1⟩
    let H := hamiltonian I commonK S
    let c : Fin 2 → ℂ := fun _ => 1
    S 0 1 = 3 / 5 ∧ H 0 1 = -(21 / 20) ∧ c ≠ 0 ∧
      ∀ μ, ∑ ν, (H μ ν - (-(41 / 32) : ℂ) * S μ ν) * c ν = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [overlap, PiLp.inner_apply, PiLp.toLp_apply, Fin.sum_univ_two, RCLike.inner_apply, map_ofNat]
  · norm_num [hamiltonian, commonK, overlap, PiLp.inner_apply, PiLp.toLp_apply, Fin.sum_univ_two, RCLike.inner_apply, map_ofNat]
  · intro h
    have hzero := congrFun h 0
    simp at hzero
  · intro μ
    fin_cases μ <;> norm_num [hamiltonian, commonK, overlap, PiLp.inner_apply, PiLp.toLp_apply,
      Fin.sum_univ_two, RCLike.inner_apply, map_ofNat]

end EHT
