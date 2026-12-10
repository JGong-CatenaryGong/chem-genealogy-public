import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Thomas–Reiche–Kuhn oscillator-strength sum rule: definitions

A finite orthonormal eigenbasis `Fin N` with energies `E : Fin N → ℝ` and position
matrix elements `x : Fin N → Fin N → ℝ`.  The oscillator strength of the
transition `n → k` is

`f k n = 2 mₑ (E k - E n) |x k n|² / ℏ²`,

and the Thomas–Reiche–Kuhn rule says that summing over every final state `k`
(including those below `n`) gives one, provided the double commutator
`⟨n|[x,[H,x]]|n⟩` takes its canonical value `ℏ²/mₑ`.
-/

namespace TRK

variable {N : ℕ}

/-- Sum-rule kernel: `∑ₖ (E k - E n) |x k n|²`, half of the diagonal double
commutator. -/
noncomputable def dipoleWeight (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ) (n : Fin N) : ℝ :=
  ∑ k, (E k - E n) * (x k n) ^ 2

/-- Diagonal matrix element `⟨n|[x,[H,x]]|n⟩ = 2 ∑ₖ (E k - E n)|x k n|²` of the
double commutator, in the energy eigenbasis. -/
noncomputable def doubleCommutatorDiag (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : ℝ :=
  2 * dipoleWeight E x n

/-- Oscillator strength `f k n = 2 mₑ (E k - E n)|x k n|²/ℏ²` of the transition
`n → k`; `ℏ²` is passed as `hbarSq`. -/
noncomputable def oscillatorStrength (me hbarSq : ℝ) (E : Fin N → ℝ)
    (x : Fin N → Fin N → ℝ) (k n : Fin N) : ℝ :=
  2 * me * ((E k - E n) * (x k n) ^ 2) / hbarSq

/-- Total oscillator strength out of the state `n`, summed over every final state. -/
noncomputable def trkSum (me hbarSq : ℝ) (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : ℝ :=
  ∑ k, oscillatorStrength me hbarSq E x k n

/-- The canonical-commutator input: the diagonal double commutator equals
`ℏ²/mₑ`, as follows from `[x̂, p̂] = iℏ` for `H = p̂²/(2mₑ) + V(x̂)`. -/
def CanonicalCommutator (me hbarSq : ℝ) (E : Fin N → ℝ) (x : Fin N → Fin N → ℝ)
    (n : Fin N) : Prop :=
  doubleCommutatorDiag E x n = hbarSq / me

/-- The position matrix is symmetric (real hermitian matrix elements). -/
def HermitianElements (x : Fin N → Fin N → ℝ) : Prop :=
  ∀ k n, x n k = x k n

end TRK
