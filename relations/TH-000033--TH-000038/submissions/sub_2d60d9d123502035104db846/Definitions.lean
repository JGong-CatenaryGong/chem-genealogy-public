/-
  Definitions.lean -- bridge premises and symbol mappings (v3)
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open KashaVavilov

/-- A quenched ladder. -/
structure LadderQuench where
  N : ℕ
  f : ℕ
  rad : ℕ → ℝ
  ic : ℕ → ℝ
  k0 : ℝ
  q : ℝ
  kq : ℝ

namespace LadderQuench

/-- Total decay rate of the quenched ladder. -/
def decayQ (w : LadderQuench) (n : ℕ) : ℝ :=
  decay w.rad w.ic n + (if n = w.f then w.kq * w.q else 0)

/-- Model fluorescence yield of the quenched ladder. -/
def modelYield (w : LadderQuench) : ℝ :=
  ∑ i ∈ Finset.range (w.N + 1),
    (w.rad i / w.decayQ i) * ∏ j ∈ Finset.Icc (i + 1) w.N, (w.ic j / w.decayQ j)

/-- The Stern-Volmer model ratio attached to the ladder. -/
def svRatio (w : LadderQuench) : ℝ :=
  SternVolmer.sternVolmerRatio w.k0 w.kq w.q

/-- Bridge premise **B1** (`B1_equal_decay_rates`): equal decay rates. -/
structure B1_equal_decay_rates (w : LadderQuench) : Prop where
  decay_eq_off : ∀ n, n ≠ w.f → w.decayQ n = decay w.rad w.ic n
  decay_gap_on : w.decayQ w.f = decay w.rad w.ic w.f + w.kq * w.q
  k0_eq : w.k0 = decay w.rad w.ic 0
  f_le : w.f ≤ w.N

end LadderQuench

/-- Candidate-space restriction **C1(2)** (`C1_two_level`). -/
def C1_two_level (w : LadderQuench) : Prop := w.N = 1 ∧ w.f = 1

/-- Candidate-space restriction **C1(4)** (`C1_four_level`). -/
def C1_four_level (w : LadderQuench) : Prop := w.N = 3 ∧ w.f = 3

/-- Candidate-space restriction **C2** (`C2_top_radiative`). -/
def C2_top_radiative (w : LadderQuench) : Prop := 0 < w.rad w.f

end ChemRelation
