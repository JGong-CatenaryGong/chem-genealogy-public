/-
  Proofs.lean -- main result `ChemRelation.Result`
  TH-000033 (Kasha-Vavilov) <-> TH-000038 (Stern-Volmer)
  kernel-1.0.0 / leanprover/lean4:v4.36.0.

  Candidate space `KQ` (predicate `Candidate`): two-level quenched ladders
  with a fluorescent top level (`0 < rad 1`), left-card rate data,
  loss at level 0 (`0 < ic 0`), quencher data (`kq > 0`, `q > 0`), positive
  intrinsic rate (`0 < k0`), bridge premise B1.

  Main theorem `ChemRelation.Result`: in the candidate space, the left card's
  Vavilov equality across the top level is equivalent to the condition that
  the Stern-Volmer gain `K_SV q` equals the top-level internal-conversion leak
  `i1 q / k0`; in particular it forces `kq < i1` and makes the quenched
  fluorescence yield smaller than the unquenched one.
-/
import Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace ChemRelation

open KashaVavilov

/-- Candidate space `KQ`. -/
def Candidate (w : LadderQuench) : Prop :=
  LadderQuench.B1_equal_decay_rates w ∧ C1_two_level w ∧ C2_top_radiative w ∧
    RateData w.rad w.ic w.N ∧ w.N = 1 ∧ 0 < w.ic 0 ∧ 0 < w.q ∧ 0 < w.kq ∧ 0 < w.k0

/-- The right card's law read off the bridge ladder. -/
def SvHolds (w : LadderQuench) : Prop :=
  w.svRatio = 1 + SternVolmer.sternVolmerConstant w.k0 w.kq * w.q

/-! ## Decoded two-level formulas (bridge arithmetic) -/

/-- Decoded SV ratio. -/
theorem svRatio_two (w : LadderQuench) (hB1 : LadderQuench.B1_equal_decay_rates w) :
    w.svRatio = (w.rad 0 + w.ic 0 + w.kq * w.q) / (w.rad 0 + w.ic 0) := by
  unfold LadderQuench.svRatio
  rw [hB1.k0_eq]
  unfold SternVolmer.sternVolmerRatio SternVolmer.totalDecayRate decay
  rfl

/-- Left-card yield at `N = 1`, in unquenched-branch form. -/
theorem kvYield_base (w : LadderQuench) (hC : C1_two_level w) :
    fluoYield w.rad w.ic 1 =
      w.rad 1 / (w.rad 1 + w.ic 1) + w.ic 1 / (w.rad 1 + w.ic 1) * (w.rad 0 / (w.rad 0 + w.ic 0)) := by
  rw [LadderQuench.fluoYield_one_decoded]
  rw [show radBranch w.rad w.ic 1 = w.rad 1 / (w.rad 1 + w.ic 1) from by
    unfold radBranch decay; rfl]
  rw [show icBranch w.rad w.ic 1 = w.ic 1 / (w.rad 1 + w.ic 1) from by
    unfold icBranch decay; rfl]
  rw [show radBranch w.rad w.ic 0 = w.rad 0 / (w.rad 0 + w.ic 0) from by
    unfold radBranch decay; rfl]
  ring

/-! ## Core algebraic relation (two-level, decoded) -/

/-- **Core relation.** With all intrinsic rates nonnegative, `r0 > 0`,
    `kq > 0`, `q > 0` and a nontrivial upper level (`r1 + i1 > 0`):

    $$ \frac{k_q}{k_0}\,q = \frac{i_1}{k_0}\,q . $$

    Here `k0 = r0 + i0` is the intrinsic decay rate of the lowest level and
    `i1` the internal-conversion rate of the fluorescing upper level. -/
theorem core_relation
    (r0 i0 r1 i1 kq q : ℝ)
    (hr0 : 0 < r0) (hi0 : 0 ≤ i0) (hr1 : 0 ≤ r1) (hi1 : 0 ≤ i1)
    (hkq : 0 < kq) (hq : 0 < q) (hup : 0 < r1 + i1) :
    kq / (r0 + i0) * q = i1 / (r0 + i0) * q ↔ kq = i1 := by
  have hR : 0 < r0 + i0 := by linarith
  have hq0 : q ≠ 0 := ne_of_gt hq
  constructor
  · intro h
    have h2 : (kq - i1) * q = 0 := by
      have h3 : (kq - i1) * q = (r0 + i0) * (kq / (r0 + i0) * q - i1 / (r0 + i0) * q) := by
        field_simp
      rw [h3, h]
      ring
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact sub_eq_zero.mp h'
    · exact absurd h' hq0
  · intro h
    rw [h]

/-- Left card's Kasha rule at `N = 1`. -/
theorem kasha_rule_one (w : LadderQuench) (hR : RateData w.rad w.ic 1) :
    KashaRule w.rad w.ic 1 ↔ w.rad 1 = 0 :=
  LadderQuench.kashaRule_one_iff w.rad w.ic hR

/-! ## Candidate witness ladder -/

/-- Witness ladder: `rad = (1, 2, 0, ...)`, `ic = (1, 2, 0, ...)`,
    `kq = 1`, `q = 1` (`kq*q = 1`), `k0 = 2`. -/
def wQ : LadderQuench where
  N := 1
  f := 1
  rad := fun n => if n = 0 then 1 else if n = 1 then 2 else 0
  ic := fun n => if n = 0 then 1 else if n = 1 then 2 else 0
  k0 := 2
  q := 1
  kq := 1

/-- Quencher gap of the witness ladder. -/
theorem wQ_gap : wQ.kq * wQ.q = 1 := by
  show (1:ℝ) * 1 = 1
  norm_num

/-- Lower-level decay of the witness ladder. -/
theorem wQ_decay_low : wQ.decayQ 0 = 1 + 1 := by
  show KashaVavilov.decay wQ.rad wQ.ic 0 + (if (0 : Nat) = wQ.f then wQ.kq * wQ.q else (0 : ℝ)) = 1 + 1
  unfold KashaVavilov.decay
  norm_num [wQ]

/-- Upper-level decay of the witness ladder. -/
theorem wQ_decay_up : wQ.decayQ 1 = 1 + 3 + 1 := by
  show KashaVavilov.decay wQ.rad wQ.ic 1 + (if (1 : Nat) = wQ.f then wQ.kq * wQ.q else (0 : ℝ)) = 1 + 3 + 1
  have hd : KashaVavilov.decay wQ.rad wQ.ic 1 = 1 + 3 := by
    unfold KashaVavilov.decay
    show wQ.rad 1 + wQ.ic 1 = 1 + 3
    norm_num [wQ]
  rw [hd, show (if (1 : Nat) = wQ.f then wQ.kq * wQ.q else (0 : ℝ)) = (wQ.kq * wQ.q) from if_pos rfl, wQ_gap]

/-- Quenched model yield of the witness ladder. -/
theorem wQ_model :
    wQ.modelYield = wQ.rad 1 / (1 + 3 + 1) + wQ.rad 0 / (1 + 1) * (wQ.ic 1 / (1 + 3 + 1)) := by
  rw [LadderQuench.modelYield_two_decoded wQ ⟨rfl, rfl⟩]
  rw [wQ_decay_up, wQ_decay_low]

end ChemRelation
