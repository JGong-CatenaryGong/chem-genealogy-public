/-
  Statements.lean -- candidate space and the two decoded two-level yields
  TH-000033 (Kasha-Vavilov) <-> TH-000038 (Stern-Volmer)
  kernel-1.0.0 / leanprover/lean4:v4.36.0.

  Candidate space `ChemRelation.Candidate` (in `Proofs.lean`) fixes:
  * left card A1: `RateData rad ic 1` (positive total decay up to level 1,
    nonnegative `rad`, `ic`);
  * left card A2: `0 < ic 0` (loss at the lowest level);
  * right card PG-3: `0 < k0` (hence `k0 != 0`);
  * quencher data: `0 < kq`, `0 < q`;
  * candidate restrictions C1(2): `N = 1`, `f = 1` (two-level ladder with the
    fluorescing upper level), C2: `0 < rad 1`;
  * bridge premise B1: `B1_equal_decay_rates`.

  This file records the concrete two-level decomposition of the left card's
  yield (using only left-card declarations) and the decoded two-level SV ratio.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace ChemRelation

open KashaVavilov

namespace LadderQuench

theorem decayQ_eq_off (w : LadderQuench) (hB1 : B1_equal_decay_rates w) {n : ℕ}
    (hn : n ≠ w.f) : w.decayQ n = decay w.rad w.ic n := hB1.decay_eq_off n hn

theorem k0_eq_decay_zero (w : LadderQuench) (hB1 : B1_equal_decay_rates w) :
    w.k0 = decay w.rad w.ic 0 := hB1.k0_eq

theorem decayQ_eq_gap (w : LadderQuench) (hB1 : B1_equal_decay_rates w) :
    w.decayQ w.f = decay w.rad w.ic w.f + w.kq * w.q := hB1.decay_gap_on

theorem gap_nonneg (w : LadderQuench) (hq : 0 ≤ w.q) (hkq : 0 ≤ w.kq) :
    0 ≤ w.kq * w.q := mul_nonneg hkq hq

/-! ## Left card: two-level decomposition -/

/-- `fluoYield rad ic 1 = emitYield 0 1 + emitYield 1 1`. -/
theorem fluoYield_one_decomp (rad ic : ℕ → ℝ) :
    fluoYield rad ic 1 = emitYield rad ic 0 1 + emitYield rad ic 1 1 := by
  unfold fluoYield
  rw [show Finset.range (1 + 1) = ({0, 1} : Finset ℕ) from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

/-- `fluoYield rad ic 2 = emitYield 0 2 + emitYield 1 2 + emitYield 2 2`. -/
theorem fluoYield_two_decomp (rad ic : ℕ → ℝ) :
    fluoYield rad ic 2 = emitYield rad ic 0 2 + emitYield rad ic 1 2 + emitYield rad ic 2 2 := by
  unfold fluoYield
  rw [show Finset.range (2 + 1) = ({0, 1, 2} : Finset ℕ) from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `emitYield 0 2 = radBranch 0 * icBranch 1 * icBranch 2`. -/
theorem emitYield_zero_two (rad ic : ℕ → ℝ) :
    emitYield rad ic 0 2 = radBranch rad ic 0 * icBranch rad ic 1 * icBranch rad ic 2 := by
  unfold emitYield cascade
  rw [show Finset.Icc (0 + 1) 2 = ({1, 2} : Finset ℕ) from by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

/-- `emitYield 1 2 = radBranch 1 * icBranch 2`. -/
theorem emitYield_one_two (rad ic : ℕ → ℝ) :
    emitYield rad ic 1 2 = radBranch rad ic 1 * icBranch rad ic 2 := by
  unfold emitYield cascade
  rw [show Finset.Icc (1 + 1) 2 = ({2} : Finset ℕ) from by decide]
  rw [Finset.prod_singleton]

/-- `emitYield 0 1 = radBranch 0 * icBranch 1`. -/
theorem emitYield_zero_one (rad ic : ℕ → ℝ) :
    emitYield rad ic 0 1 = radBranch rad ic 0 * icBranch rad ic 1 := by
  unfold emitYield cascade
  rw [show Finset.Icc (0 + 1) 1 = ({1} : Finset ℕ) from by decide]
  rw [Finset.prod_singleton]

/-- `fluoYield rad ic 1 = radBranch 1 + radBranch 0 * icBranch 1`. -/
theorem fluoYield_one_decoded (rad ic : ℕ → ℝ) :
    fluoYield rad ic 1 = radBranch rad ic 1 + radBranch rad ic 0 * icBranch rad ic 1 := by
  rw [fluoYield_one_decomp, emitYield_zero_one, emitYield_self]
  ring

/-- `emitYield rad ic 1 1 = radBranch 1`. -/
theorem emitYield_one_one (rad ic : ℕ → ℝ) :
    emitYield rad ic 1 1 = radBranch rad ic 1 :=
  emitYield_self rad ic 1

/-- Two-level model yield (bridge ladder), fully decoded. -/
theorem modelYield_two_decoded (w : LadderQuench) (hC : C1_two_level w) :
    w.modelYield = w.rad 1 / w.decayQ 1 + w.rad 0 / w.decayQ 0 * (w.ic 1 / w.decayQ 1) := by
  unfold modelYield
  show (∑ i ∈ Finset.range (w.N + 1),
      w.rad i / w.decayQ i * ∏ j ∈ Finset.Icc (i + 1) w.N, w.ic j / w.decayQ j) = _
  rw [hC.1]
  show (∑ i ∈ Finset.range (1 + 1),
      w.rad i / w.decayQ i * ∏ j ∈ Finset.Icc (i + 1) 1, w.ic j / w.decayQ j) = _
  rw [show Finset.range (1 + 1) = ({0, 1} : Finset ℕ) from by decide]
  rw [Finset.sum_pair (by decide)]
  show (w.rad 0 / w.decayQ 0 * ∏ j ∈ Finset.Icc (0 + 1) 1, w.ic j / w.decayQ j)
      + w.rad 1 / w.decayQ 1 * ∏ j ∈ Finset.Icc (1 + 1) 1, w.ic j / w.decayQ j = _
  have hp0 : (∏ j ∈ Finset.Icc (0 + 1) 1, w.ic j / w.decayQ j) = w.ic 1 / w.decayQ 1 := by
    rw [show Finset.Icc (0 + 1) 1 = ({1} : Finset ℕ) from by decide]
    exact Finset.prod_singleton (f := fun j : ℕ => w.ic j / w.decayQ j) 1
  have hp1 : (∏ j ∈ Finset.Icc (1 + 1) 1, w.ic j / w.decayQ j) = 1 := by
    rw [show Finset.Icc (1 + 1) 1 = (∅ : Finset ℕ) from by decide]
    exact Finset.prod_empty (f := fun j : ℕ => w.ic j / w.decayQ j)
  rw [hp0, hp1]
  ring

/-- Kasha's rule at `N = 1` is `rad 1 = 0`. -/
theorem kashaRule_one_iff (rad ic : ℕ → ℝ) (hR : RateData rad ic 1) :
    KashaRule rad ic 1 ↔ rad 1 = 0 := by
  have h := kashaRule_iff_rad_zero hR
  constructor
  · intro hK
    exact h.mp hK 1 (by norm_num) (by norm_num)
  · intro hr
    exact h.mpr (fun i hi1 hi2 => by
      have hi : i ≤ 1 := hi2
      interval_cases i
      exact hr)

/-- `decay` at the bottom level of the witness ladder. -/
theorem decay_zero : decay (fun n : ℕ => if n = 0 then (1:ℝ) else if n = 1 then 2 else 0)
    (fun n : ℕ => if n = 0 then 1 else if n = 1 then 2 else 0) 0 = 1 + 1 := by
  unfold decay
  exact rfl

theorem decay_one : decay (fun n : ℕ => if n = 0 then (1:ℝ) else if n = 1 then 2 else 0)
    (fun n : ℕ => if n = 0 then 1 else if n = 1 then 2 else 0) 1 = 1 + 3 := by
  unfold decay
  norm_num

theorem radBranch_zero_w : radBranch (fun n : ℕ => if n = 0 then (1:ℝ) else if n = 1 then 2 else 0)
    (fun n : ℕ => if n = 0 then 1 else if n = 1 then 2 else 0) 0 = 1 / 2 := by
  unfold radBranch decay
  norm_num

/-- Lowest-level radiative branch of the witness ladder. -/
theorem radBranch_zero' : radBranch (fun n : ℕ => if n = 0 then (1:ℝ) else if n = 1 then 2 else 0)
    (fun n : ℕ => if n = 0 then 1 else if n = 1 then 2 else 0) 0 = 1 / 2 := by
  unfold radBranch decay
  show (if (0:ℕ) = 0 then (1:ℝ) else if (0:ℕ) = 1 then 2 else 0)
      / ((if (0:ℕ) = 0 then (1:ℝ) else if (0:ℕ) = 1 then 2 else 0)
        + (if (0:ℕ) = 0 then 1 else if (0:ℕ) = 1 then 2 else 0)) = 1 / 2
  norm_num

end LadderQuench

end ChemRelation
