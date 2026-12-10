/-
Formalization package for TH-000066 (CICOUNT).
Full-CI singlet configuration-space dimension: proofs.
-/
import Definitions
import ChemLean.Kernel.Dimensions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CICOUNT

/-! ## Basic cast lemmas -/

/-- Casting the successor factorial into `Rat`. -/
lemma cast_factorial_succ (n : Nat) :
    ((n + 1).factorial : Rat) = ((n : Rat) + 1) * (n.factorial : Rat) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- Factorials are nonzero after casting into `Rat`. -/
lemma cast_factorial_ne_zero (n : Nat) : ((n.factorial : Rat)) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-! ## The main closed-form identity -/

/-- For `K >= 1` and `0 <= m <= K` the factorial and binomial closed forms of the
singlet full-CI configuration count agree. -/
theorem csfDimension_eq (K m : Nat) (hK : 1 <= K) (hm : m <= K) :
    csfDimensionFactorial K m = csfDimensionBinomial K m := by
  unfold csfDimensionFactorial csfDimensionBinomial
  have h1 : m <= K + 1 := Nat.le_trans hm (Nat.le_succ K)
  have h2 : m + 1 <= K + 1 := Nat.succ_le_succ hm
  have e1 : K + 1 - m = K - m + 1 :=
    Nat.sub_eq_of_eq_add (by rw [Nat.add_right_comm (K - m) 1 m, Nat.sub_add_cancel hm])
  have e2 : K + 1 - (m + 1) = K - m :=
    Nat.sub_eq_of_eq_add (by rw [<- Nat.add_assoc, Nat.sub_add_cancel hm])
  rw [Nat.cast_choose (K := Rat) h1, Nat.cast_choose (K := Rat) h2, e1, e2]
  rw [cast_factorial_succ K, cast_factorial_succ m, cast_factorial_succ (K - m)]
  have hK1 : ((K : Rat) + 1) ≠ 0 := by
    have hpos : (0 : Rat) < (K : Rat) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
    linarith
  have hf1 : ((K.factorial : Rat)) ≠ 0 := cast_factorial_ne_zero K
  have hf2 : ((m.factorial : Rat)) ≠ 0 := cast_factorial_ne_zero m
  have hf3 : (((K - m).factorial : Rat)) ≠ 0 := cast_factorial_ne_zero (K - m)
  have hm1 : (((m : Rat) + 1)) ≠ 0 := by positivity
  have hkm1 : (((K - m : Rat) + 1)) ≠ 0 := by
    have hmc : (m : Rat) ≤ (K : Rat) := by exact_mod_cast hm
    linarith
  field_simp

/-! ## Symmetry of the count -/

/-- The count is symmetric under exchanging occupied and empty orbitals: `D(K, m) = D(K, K - m)`. -/
theorem csfDimensionFactorial_symm (K m : Nat) (hm : m ≤ K) :
    csfDimensionFactorial K m = csfDimensionFactorial K (K - m) := by
  unfold csfDimensionFactorial
  have h1 : K - (K - m) = m := Nat.sub_sub_self hm
  rw [h1]
  rw [Nat.add_comm (K - m) 1]
  ring

/-! ## Concrete values -/

theorem csfDimension_two_one : csfDimensionBinomial 2 1 = 3 := by
  unfold csfDimensionBinomial
  norm_num [Nat.choose]

theorem csfDimension_three_one : csfDimensionBinomial 3 1 = 6 := by
  unfold csfDimensionBinomial
  norm_num [Nat.choose]

theorem csfDimension_five_one : csfDimensionBinomial 5 1 = 15 := by
  unfold csfDimensionBinomial
  norm_num [Nat.choose]

/-! ## Closed-shell determinants -/

theorem closedShell_zero (K : Nat) : closedShellCount K 0 = 1 := by
  unfold closedShellCount
  exact Nat.choose_zero_right K

theorem closedShell_full (K : Nat) : closedShellCount K K = 1 := by
  unfold closedShellCount
  exact Nat.choose_self K

/-! ## Kernel dimension tag -/

/-- A combinatorial configuration count is a pure number: all SI exponents vanish. -/
theorem csfCount_dimensionless :
    ChemLean.Kernel.Dimension.dimensionless.L = 0 ∧
    ChemLean.Kernel.Dimension.dimensionless.M = 0 ∧
    ChemLean.Kernel.Dimension.dimensionless.T = 0 := ⟨rfl, rfl, rfl⟩

theorem csfDimensionFactorial_two_one : csfDimensionFactorial 2 1 = 3 := by
  unfold csfDimensionFactorial
  norm_num [Nat.factorial]

theorem csfDimensionFactorial_three_symm :
    csfDimensionFactorial 3 1 = csfDimensionFactorial 3 2 := by
  rw [csfDimensionFactorial_symm 3 1 (by decide)]

end CICOUNT
