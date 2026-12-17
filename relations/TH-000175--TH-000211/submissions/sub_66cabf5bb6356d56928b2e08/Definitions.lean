import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Russell–Saunders terms (TH-000175) vs Landé interval rule (TH-000211)

The left endpoint (LS) stores doubled angular momenta `tL = 2L`, `tS = 2S` as
natural numbers, enumerates the allowed doubled total angular momenta
`LS.JValues tL tS = {|tL − tS|, |tL − tS| + 2, …, tL + tS}` and proves the
state-count identity `∑_J (2J+1) = (2L+1)(2S+1)`.

The right endpoint (Landé) works with real `L, S ≥ 0`, the ladder
`J_n = |L − S| + n` for `n : ℕ` cut by `AllowedLevel n` (`J_n ≤ L + S`),
first-order levels `E_n = E_0 + (A/2)[J_n(J_n+1) − L(L+1) − S(S+1)]` and the
interval rule `E_{n+1} − E_n = A J_{n+1}`.

This file builds the bridge: `termOf tL tS` instantiates the Landé term with
`L = tL/2`, `S = tS/2`; `weight tL tS n = 2 J_n + 1` is the `M_J`-multiplet
weight of the `n`-th Landé level; `levelCount tL tS = min tL tS + 1` is the
number of Landé levels of the term.
-/

namespace ChemRelation

open scoped BigOperators

/-- The Landé term attached to the Russell–Saunders doubled quantum numbers
`tL = 2L`, `tS = 2S`: real `L = tL/2`, `S = tS/2`. -/
noncomputable def termOf (tL tS : ℕ) : ChemLean.Lande.TermData where
  L := (tL : ℝ) / 2
  S := (tS : ℝ) / 2
  hL := by positivity
  hS := by positivity

/-- The `M_J`-multiplet weight `2J_n + 1` of the `n`-th Landé level. -/
noncomputable def weight (tL tS : ℕ) (n : ℕ) : ℝ :=
  2 * (termOf tL tS).J n + 1

/-- Number of Landé fine-structure levels: `2 min(L,S) + 1 = min tL tS + 1`. -/
def levelCount (tL tS : ℕ) : ℕ := Nat.min tL tS + 1

end ChemRelation
