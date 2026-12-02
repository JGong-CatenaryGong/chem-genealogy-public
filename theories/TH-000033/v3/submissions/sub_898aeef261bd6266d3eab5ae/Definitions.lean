/-
  TH-000033 -- Kasha-Vavilov Rule (KV)
  Definitions.lean -- Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0

  Self-contained reconstruction of the finite excited-state ladder model that
  the Theory Card's statement is about (statement_source:
  vendor/PhotoLean/PhotoLean/KashaVavilov/Criterion.lean, Kasha Basic/Criterion).

  A ladder has levels 0,1,...,N. Level 0 is the lowest excited state; rad n and
  ic n are nonnegative radiative and nonradiative rates. Every extra premise
  needed by a result is carried by the explicit structure `RateData`, never
  hidden in a definition. No new chemistry is claimed beyond the card.

  Only the minimal Mathlib modules actually used are imported.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace KashaVavilov

/-- Total decay rate of a level: radiative plus nonradiative channel. -/
def decay (rad ic : ℕ → ℝ) (n : ℕ) : ℝ := rad n + ic n

/-- Probability that level `n` decays radiatively. -/
def radBranch (rad ic : ℕ → ℝ) (n : ℕ) : ℝ := rad n / decay rad ic n

/-- Probability that level `n` decays nonradiatively (internal conversion for
    `n ≥ 1`, loss to the ground state for `n = 0`). -/
def icBranch (rad ic : ℕ → ℝ) (n : ℕ) : ℝ := ic n / decay rad ic n

/-- Probability that excitation at `N` reaches `i` without emitting. -/
def cascade (rad ic : ℕ → ℝ) (i N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc (i + 1) N, icBranch rad ic j

/-- Time-integrated emission yield of level `i` under excitation at `N`. -/
def emitYield (rad ic : ℕ → ℝ) (i N : ℕ) : ℝ :=
  radBranch rad ic i * cascade rad ic i N

/-- Total fluorescence quantum yield under excitation at level `N`. -/
def fluoYield (rad ic : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), emitYield rad ic i N

/-- Emission from levels strictly above the lowest one (the Kasha leak). -/
def upperYield (rad ic : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, emitYield rad ic i N

/-- Exact Kasha rule: no emission above the lowest excited state. -/
def KashaRule (rad ic : ℕ → ℝ) (N : ℕ) : Prop := upperYield rad ic N = 0

/-- Vavilov's rule at one step: the total yield is unchanged from `N` to `N+1`. -/
def VavilovAt (rad ic : ℕ → ℝ) (N : ℕ) : Prop :=
  fluoYield rad ic (N + 1) = fluoYield rad ic N

/-- Vavilov's rule up to level `N`. -/
def VavilovUpTo (rad ic : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i, i < N → VavilovAt rad ic i

/-- Standing rate-data premise bundle: positive total decay up to `N` and
    nonnegative radiative and nonradiative rates everywhere. -/
structure RateData (rad ic : ℕ → ℝ) (N : ℕ) : Prop where
  decay_pos : ∀ n, n ≤ N → 0 < decay rad ic n
  rad_nonneg : ∀ n, 0 ≤ rad n
  ic_nonneg : ∀ n, 0 ≤ ic n

/-- Rate-data restriction to a lower excitation level. -/
theorem rateDataMono {rad ic : ℕ → ℝ} {M N : ℕ} (h : RateData rad ic N) (hMN : M ≤ N) :
    RateData rad ic M :=
  ⟨fun n hn => h.decay_pos n (le_trans hn hMN), h.rad_nonneg, h.ic_nonneg⟩

end KashaVavilov
