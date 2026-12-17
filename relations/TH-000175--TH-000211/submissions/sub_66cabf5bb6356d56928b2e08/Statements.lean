import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

open scoped BigOperators

/-- Doubled Landé quantum numbers recover the LS doubled `tJ` values:
`2J_n = |tL − tS| + 2n = jHalf + 2n`. -/
def doublingStatement : Prop :=
  ∀ (tL tS n : ℕ),
    2 * (termOf tL tS).J n = (LS.jHalf tL tS : ℝ) + 2 * (n : ℝ)

/-- The Landé allowed-range predicate is exactly `n ≤ min tL tS`, matching the LS
index range. -/
def allowedIffStatement : Prop :=
  ∀ (tL tS n : ℕ), (termOf tL tS).AllowedLevel n ↔ n ≤ Nat.min tL tS

/-- The number of LS allowed `J` values equals the number of Landé levels. -/
def levelCountStatement : Prop :=
  ∀ (tL tS : ℕ), (LS.JValues tL tS).card = levelCount tL tS

/-- The LS state-count identity transported to the Landé ladder:
`∑_n (2J_n + 1) = (2L + 1)(2S + 1)`. -/
def stateCountStatement : Prop :=
  ∀ (tL tS : ℕ),
    ∑ n ∈ Finset.range (levelCount tL tS), weight tL tS n =
      (LS.termDimension tL tS : ℝ)

/-- The kernel partition function of the LS term equals the sum of Landé
multiplet weights `∑_n (2J_n + 1)`. -/
def partitionStatement : Prop :=
  ∀ (tL tS : ℕ),
    (LS.termLevels tL tS).partitionFunction =
      ∑ n ∈ Finset.range (levelCount tL tS), weight tL tS n

/-- Weighted second-moment identity underlying the centre-of-gravity theorem:
`∑_n (2J_n + 1) J_n(J_n + 1) = (2L+1)(2S+1)(L(L+1)+S(S+1))`. -/
def weightedMomentStatement : Prop :=
  ∀ (tL tS : ℕ),
    ∑ n ∈ Finset.range (levelCount tL tS),
        weight tL tS n * ((termOf tL tS).J n * ((termOf tL tS).J n + 1)) =
      (LS.termDimension tL tS : ℝ) *
        ((termOf tL tS).L * ((termOf tL tS).L + 1) +
          (termOf tL tS).S * ((termOf tL tS).S + 1))

/-- Centre of gravity: weighted by the LS state multiplicities `2J_n + 1`, the
Landé spin–orbit energies average to zero. -/
def centerOfGravityStatement : Prop :=
  ∀ (tL tS : ℕ) (A : ℝ),
    ∑ n ∈ Finset.range (levelCount tL tS),
        weight tL tS n * (termOf tL tS).spinOrbitEnergy A ((termOf tL tS).J n) = 0

/-- Telescoping intervals: the Landé interval rule summed over the term gives
`∑_{n<min tL tS} A J_{n+1} = E_{last} − E_{first}`. -/
def telescopingStatement : Prop :=
  ∀ (tL tS : ℕ) (A E0 : ℝ),
    ∑ n ∈ Finset.range (Nat.min tL tS), A * (termOf tL tS).J (n + 1) =
      ((termOf tL tS).levelEnergy A E0 (Nat.min tL tS) -
        (termOf tL tS).levelEnergy A E0 0).val

/-- Composite relation result. -/
def ResultStatement : Prop :=
  doublingStatement ∧ allowedIffStatement ∧ levelCountStatement ∧
  stateCountStatement ∧ partitionStatement ∧ weightedMomentStatement ∧
  centerOfGravityStatement ∧ telescopingStatement

/-- Non-empty concrete witness: the `³P` term (`tL = tS = 2`, `L = S = 1`,
`J = 0, 1, 2`, weights `1, 3, 5`, energies at `A = 1`, `E0 = 0`: `−2, −1, 1`). -/
def witnessStatement : Prop :=
  (termOf 2 2).J 0 = 0 ∧ (termOf 2 2).J 1 = 1 ∧ (termOf 2 2).J 2 = 2 ∧
  weight 2 2 0 = 1 ∧ weight 2 2 1 = 3 ∧ weight 2 2 2 = 5 ∧
  ((termOf 2 2).levelEnergy 1 0 0).val = -2 ∧
  ((termOf 2 2).levelEnergy 1 0 1).val = -1 ∧
  ((termOf 2 2).levelEnergy 1 0 2).val = 1

end ChemRelation
