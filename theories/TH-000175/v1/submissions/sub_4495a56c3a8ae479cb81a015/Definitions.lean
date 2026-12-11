import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import ChemLean.Kernel.StatMech

/-!
# Russell–Saunders term structure: definitions

The model works with **doubled** angular momenta `tL = 2L` and `tS = 2S`, so that both
integer and half-integer `L, S` are covered by natural numbers.

* `multiplicity tS = 2S + 1`
* a term `^(2S+1)L` has `termDimension tL tS = (2L+1)(2S+1)` magnetic states
* the allowed total angular momenta are `tJ = |tL - tS|, |tL - tS| + 2, …, tL + tS`,
  collected in `JValues tL tS`, each contributing `tJ + 1 = 2J + 1` states
* `coupledDimension` sums those contributions
* `mStates tJ` counts the `M_J` values of an integral `J` as a `Finset ℤ`
* `termLevels tL tS` embeds the term degeneracy into the kernel's discrete canonical
  ensemble (`ChemLean.Kernel.DiscreteEnsemble`) with unit degeneracy at zero energy.
-/

namespace LS

/-- Multiplicity `2S + 1` of a term, expressed through `tS = 2S`. -/
def multiplicity (tS : ℕ) : ℕ := tS + 1

/-- Number of magnetic states `(2L+1)(2S+1)` of an uncoupled Russell–Saunders term. -/
def termDimension (tL tS : ℕ) : ℕ := (tL + 1) * (tS + 1)

/-- `tJ` of the lowest allowed total angular momentum, i.e. `2|L - S| = |tL - tS|`. -/
def jHalf (tL tS : ℕ) : ℕ := Nat.max tL tS - Nat.min tL tS

/-- Allowed doubled total angular momenta `tJ = 2J`, with `J = |L-S|, …, L+S`. -/
def JValues (tL tS : ℕ) : Finset ℕ :=
  (Finset.range (Nat.min tL tS + 1)).image (fun k => jHalf tL tS + 2 * k)

/-- Total number of states obtained after recoupling, `∑_J (2J+1)`. -/
def coupledDimension (tL tS : ℕ) : ℕ := (JValues tL tS).sum (fun tJ => tJ + 1)

/-- The `M_J` values `-J, …, J` of an integral `J`, as a finite set of integers. -/
def mStates (tJ : ℕ) : Finset ℤ := Finset.Icc (-(tJ : ℤ)) (tJ : ℤ)

/-- Number of magnetic substates `2J + 1` of the level `J`. -/
def mStateCount (tJ : ℕ) : ℕ := (mStates tJ).card

/-- A degenerate ensemble over `n` microstates: all energies zero, unit degeneracy,
inverse temperature `β = 1`. Its kernel partition function is the number of states. -/
noncomputable def termEnsemble (n : ℕ) (h : 0 < n) :
    ChemLean.Kernel.DiscreteEnsemble (Fin n) :=
  { energy := fun _ => 0
    degeneracy := fun _ => 1
    degeneracy_pos := by intro i; norm_num
    beta := 1
    beta_pos := by norm_num
    nonempty := ⟨⟨0, h⟩⟩ }

/-- The Russell–Saunders term as a kernel discrete ensemble over its `(2L+1)(2S+1)`
magnetic states. -/
noncomputable def termLevels (tL tS : ℕ) :
    ChemLean.Kernel.DiscreteEnsemble (Fin (termDimension tL tS)) :=
  termEnsemble (termDimension tL tS) (Nat.mul_pos (Nat.succ_pos tL) (Nat.succ_pos tS))

end LS
