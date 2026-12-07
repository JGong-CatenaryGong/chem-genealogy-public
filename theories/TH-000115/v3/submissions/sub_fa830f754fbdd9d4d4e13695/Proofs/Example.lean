import Statements
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace EQUIL
open ChemLean.Kernel

theorem two_species_equilibrium (R T : ℝ) (hR : 0 < R) (hT : 0 < T) :
    let r : ReactionStoichiometry Bool := {coeff := fun i => if i then 1 else -1}
    let a : Bool → Set.Ioi (0 : ℝ) := fun i =>
      if i then ⟨4, by norm_num⟩ else ⟨2, by norm_num⟩
    let μ₀ : Bool → ℝ := fun i => -(R*T*Real.log (a i : ℝ))
    let μ : Bool → ℝ := fun _ => 0
    (quotient r a).Q = 2 ∧ reactionG r μ = 0 ∧
      reactionG r μ₀ = -(R*T*Real.log 2) ∧
      Real.exp (-reactionG r μ₀ / (R*T)) = 2 := by
  intro r a μ₀ μ
  have hQ : (quotient r a).Q = 2 := by
    norm_num [quotient, Fintype.prod_bool, r, a, Real.rpow_neg_one]
  have hz : reactionG r μ = 0 := by simp [reactionG, μ]
  have h := mass_action r a μ μ₀ R T hR hT (by intro i; simp [μ, μ₀])
  refine ⟨hQ, hz, ?_, (h.2.mp hz).symm.trans hQ⟩
  have hshift := h.1
  rw [hz, hQ] at hshift
  linarith

end EQUIL
