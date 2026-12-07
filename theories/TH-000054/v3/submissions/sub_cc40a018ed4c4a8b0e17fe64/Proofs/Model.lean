import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace LCAO

theorem stationary_iff_secular {K : Type*} [CommRing K] {n : ℕ}
    (H S : Fin n → Fin n → K) (E : K) (c : Fin n → K) :
    Stationary (residual H S E c) ↔ Secular H S E c := by
  constructor
  · intro h μ
    simpa [ite_mul] using h (fun ν => if ν = μ then 1 else 0)
  · intro h w
    simp [h (_)]

theorem pauli (slots : Bool → Bool) : occupation slots ≤ 2 ∧
    (occupation slots = 2 ↔ slots true = true ∧ slots false = true) := by
  cases h : slots true <;> cases g : slots false <;> simp [occupation, h, g]

theorem positive_iff {m : ℕ} (labels : Fin m → Kind) (slots : Fin m → Bool → Bool) :
    0 < (bondOrder (electrons labels slots .bonding) (electrons labels slots .antibonding)).val ↔
      electrons labels slots .antibonding < electrons labels slots .bonding := by
  unfold bondOrder ChemLean.Kernel.Quantity.ofReal
  rw [div_pos_iff_of_pos_right (by norm_num), sub_pos, Nat.cast_lt]

theorem signedWitness : (bondOrder 1 0).val = 1 / 2 ∧ (bondOrder 0 1).val = -(1 / 2) := by
  norm_num [bondOrder, ChemLean.Kernel.Quantity.ofReal]

theorem fillingWitness : occupation (fun _ => true) = 2 ∧
    (bondOrder (electrons (m := 1) (fun _ => .bonding) (fun _ s => s) .bonding)
      (electrons (m := 1) (fun _ => .bonding) (fun _ s => s) .antibonding)).val = 1 / 2 := by
  norm_num [occupation, electrons, Fin.sum_univ_one, bondOrder, ChemLean.Kernel.Quantity.ofReal]

theorem secularWitness : ∃ c : Fin 1 → ℤ, c ≠ 0 ∧
    Stationary (residual (fun _ _ => 6) (fun _ _ => 2) 3 c) ∧
    ¬ Stationary (residual (fun _ _ => 6) (fun _ _ => 2) 2 c) := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · apply (stationary_iff_secular ..).2
    intro μ
    norm_num [residual]
  · intro h
    have := (stationary_iff_secular ..).1 h 0
    norm_num [residual, Fin.sum_univ_one] at this

end LCAO
