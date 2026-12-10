/-
  Interface copy of the accepted left theory TH-000054 v3
  "LCAO Molecular-Orbital Theory and Bond Order" (LCAO分子轨道理论与键级)
  submission sub_cc40a018ed4c4a8b0e17fe64,
  repo commit 7bd84b56da01352c23c81640bdd8c07f48c92e13.

  Declaration names and signatures are copied verbatim from the accepted
  artifact.  Only the module imports are consolidated: the accepted files
  `Definitions.lean`, `Statements.lean` and `Proofs/Model.lean` are merged
  here so that this relation package can import the left endpoint without
  the duplicate module name `Theory`.

  已接受左端理论 TH-000054 v3（提交 sub_cc40a018ed4c4a8b0e17fe64）的接口副本。
  声明名与签名逐字保留；仅合并模块导入，以便本关系工件引用左端。
-/

import ChemLean.Kernel.Dimensions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace LCAO
open ChemLean.Kernel

def expand {K X : Type*} [CommRing K] {n : ℕ} (φ : Fin n → X → K) (c : Fin n → K) (x : X) : K :=
  ∑ μ, c μ * φ μ x

def residual {K : Type*} [CommRing K] {n : ℕ} (H S : Fin n → Fin n → K) (E : K)
    (c : Fin n → K) (μ : Fin n) : K := ∑ ν, (H μ ν - E * S μ ν) * c ν

def Stationary {K : Type*} [CommRing K] {n : ℕ} (r : Fin n → K) : Prop :=
  ∀ w : Fin n → K, (∑ μ, w μ * r μ) = 0

inductive Kind where | bonding | antibonding | nonbonding deriving DecidableEq

def occupation (slots : Bool → Bool) : ℕ := (slots true).toNat + (slots false).toNat

def electrons {m : ℕ} (labels : Fin m → Kind) (slots : Fin m → Bool → Bool) (k : Kind) : ℕ :=
  ∑ i, if labels i = k then occupation (slots i) else 0

noncomputable def bondOrder (bonding antibonding : ℕ) : Quantity Dimension.dimensionless :=
  Quantity.ofReal (((bonding : ℝ) - antibonding) / 2)

end LCAO

namespace LCAO

def Secular {K : Type*} [CommRing K] {n : ℕ} (H S : Fin n → Fin n → K) (E : K)
    (c : Fin n → K) : Prop := ∀ μ, residual H S E c μ = 0

end LCAO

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
