/-
  Proofs/LeftInterface.lean — source-annotated interface copy of the accepted
  Theory Card TH-000033 v3 (Kasha–Vavilov Rule).

  Source: theory_no `TH-000033`, version `3`,
          submission_id `sub_898aeef261bd6266d3eab5ae`,
          repo_path `theories/TH-000033/v3/submissions/sub_898aeef261bd6266d3eab5ae`,
          repo_commit `bf5b0d5ad0f8d6167e269ecb8e6f9faf7326f2c9`.
  Declarations, signatures and proof texts are copied verbatim from the accepted
  artifact's `Definitions.lean`, `Statements.lean` and `Proofs.lean`; the only
  edits are (a) this source banner, and (b) removal of the intra-artifact imports
  `import Definitions` / `import Statements` / `import Proofs` together with
  hoisting of the remaining (already minimal, non-blanket) Mathlib imports to the
  file head, because the three accepted modules are concatenated in dependency
  order. No declaration is renamed, strengthened or weakened.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
/-
  TH-000033 -- Kasha-Vavilov Rule (KV)
  Statements.lean -- Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0

  The four card rows as explicit Prop aliases.  They mirror the card's
  statement_zh / statement_en verbatim in quantifier structure; no premise is
  hidden inside these aliases.
-/

set_option maxHeartbeats 0

noncomputable section

namespace KashaVavilov

/-- Card row (1): Kasha holds, Vavilov fails, with loss at the lowest level. -/
def KashaNotVavilovStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 2 ∧ KashaRule rad ic 1 ∧
    ¬ VavilovAt rad ic 1 ∧ 0 < ic 0

/-- Card row (2): Vavilov holds, Kasha fails, with loss at the lowest level. -/
def VavilovNotKashaStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 2 ∧ VavilovAt rad ic 1 ∧
    ¬ KashaRule rad ic 1 ∧ 0 < ic 0

/-- Card row (3): with a loss channel at the lowest level the closed rules agree. -/
def EquivUnderLossStatement : Prop :=
  ∀ rad ic : ℕ → ℝ, ∀ N : ℕ, RateData rad ic N → 0 < ic 0 →
    (KashaRule rad ic N ↔ VavilovUpTo rad ic N)

/-- Card row (4): at the lossless boundary the closed forms separate. -/
def LosslessSeparationStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 1 ∧ ic 0 = 0 ∧
    VavilovUpTo rad ic 1 ∧ ¬ KashaRule rad ic 1

/-- The card's four-part adjudication (no extra conjunct). -/
def AdjudicationStatement : Prop :=
  KashaNotVavilovStatement ∧ VavilovNotKashaStatement ∧
    EquivUnderLossStatement ∧ LosslessSeparationStatement

/-- Nontriviality check: the exact Kasha rule is realized at a positive
    excitation level by an admissible ladder with a loss channel. -/
def NontrivialityStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 1 ∧ KashaRule rad ic 1 ∧ 0 < ic 0

end KashaVavilov
/-
  TH-000033 -- Kasha-Vavilov Rule (KV)
  Proofs.lean -- Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0

  Cascade laws and the four-part adjudication.  Every positivity used below is
  either a field of `RateData` or an explicit hypothesis; no modelling premise
  is hidden in a definition.  Witness values are closed rational computations.
-/

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace KashaVavilov

/-! ## Branch and cascade laws -/

theorem radBranch_add_icBranch {rad ic : ℕ → ℝ} {n : ℕ} (h : decay rad ic n ≠ 0) :
    radBranch rad ic n + icBranch rad ic n = 1 := by
  unfold radBranch icBranch
  rw [← add_div]
  exact div_self h

theorem radBranch_nonneg {rad ic : ℕ → ℝ} {N n : ℕ} (h : RateData rad ic N) (hn : n ≤ N) :
    0 ≤ radBranch rad ic n := by
  unfold radBranch
  exact div_nonneg (h.rad_nonneg n) (le_of_lt (h.decay_pos n hn))

theorem icBranch_nonneg {rad ic : ℕ → ℝ} {N n : ℕ} (h : RateData rad ic N) (hn : n ≤ N) :
    0 ≤ icBranch rad ic n := by
  unfold icBranch
  exact div_nonneg (h.ic_nonneg n) (le_of_lt (h.decay_pos n hn))

theorem cascade_self (rad ic : ℕ → ℝ) (i : ℕ) : cascade rad ic i i = 1 := by
  unfold cascade
  rw [Finset.Icc_eq_empty (by omega)]
  simp

theorem cascade_succ {rad ic : ℕ → ℝ} {i N : ℕ} (h : i ≤ N) :
    cascade rad ic i (N + 1) = icBranch rad ic (N + 1) * cascade rad ic i N := by
  unfold cascade
  rw [Finset.prod_Icc_succ_top (by omega : i + 1 ≤ N + 1), mul_comm]

theorem cascade_nonneg {rad ic : ℕ → ℝ} {N i : ℕ} (h : RateData rad ic N) (_hi : i ≤ N) :
    0 ≤ cascade rad ic i N := by
  unfold cascade
  exact Finset.prod_nonneg fun j hj => icBranch_nonneg h (Finset.mem_Icc.mp hj).2

theorem emitYield_succ {rad ic : ℕ → ℝ} {i N : ℕ} (h : i ≤ N) :
    emitYield rad ic i (N + 1) = icBranch rad ic (N + 1) * emitYield rad ic i N := by
  unfold emitYield
  rw [cascade_succ h]
  ring

theorem emitYield_self (rad ic : ℕ → ℝ) (i : ℕ) : emitYield rad ic i i = radBranch rad ic i := by
  unfold emitYield
  rw [cascade_self, mul_one]

theorem emitYield_succ_self (rad ic : ℕ → ℝ) (N : ℕ) :
    emitYield rad ic (N + 1) (N + 1) = radBranch rad ic (N + 1) :=
  emitYield_self rad ic (N + 1)

theorem emitYield_nonneg {rad ic : ℕ → ℝ} {N i : ℕ} (h : RateData rad ic N) (hi : i ≤ N) :
    0 ≤ emitYield rad ic i N := by
  unfold emitYield
  exact mul_nonneg (radBranch_nonneg h hi) (cascade_nonneg h hi)

theorem upperYield_zero (rad ic : ℕ → ℝ) : upperYield rad ic 0 = 0 := by
  unfold upperYield
  simp

theorem upperYield_nonneg {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic N) :
    0 ≤ upperYield rad ic N := by
  unfold upperYield
  exact Finset.sum_nonneg fun i hi => emitYield_nonneg h (Finset.mem_Icc.mp hi).2

theorem fluoYield_zero (rad ic : ℕ → ℝ) : fluoYield rad ic 0 = radBranch rad ic 0 := by
  unfold fluoYield
  rw [Finset.sum_range_one, emitYield_self]

theorem fluoYield_nonneg {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic N) :
    0 ≤ fluoYield rad ic N := by
  unfold fluoYield
  exact Finset.sum_nonneg fun i hi =>
    emitYield_nonneg h (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem fluoYield_eq_low_add_upper {rad ic : ℕ → ℝ} {N : ℕ} (_h : RateData rad ic N) :
    fluoYield rad ic N = emitYield rad ic 0 N + upperYield rad ic N := by
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold fluoYield upperYield
  rw [hrange, Finset.sum_insert (by simp)]

theorem fluoYield_succ {rad ic : ℕ → ℝ} {N : ℕ} (_h : RateData rad ic (N + 1)) :
    fluoYield rad ic (N + 1) =
      radBranch rad ic (N + 1) + icBranch rad ic (N + 1) * fluoYield rad ic N := by
  calc fluoYield rad ic (N + 1)
      = (∑ x ∈ Finset.range (N + 1), emitYield rad ic x (N + 1))
          + emitYield rad ic (N + 1) (N + 1) := by
        rw [fluoYield, Finset.sum_range_succ]
    _ = (∑ x ∈ Finset.range (N + 1), icBranch rad ic (N + 1) * emitYield rad ic x N)
          + emitYield rad ic (N + 1) (N + 1) := by
        rw [Finset.sum_congr rfl
          (fun x hx => emitYield_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hx)))]
    _ = icBranch rad ic (N + 1) * (∑ x ∈ Finset.range (N + 1), emitYield rad ic x N)
          + emitYield rad ic (N + 1) (N + 1) := by
        rw [Finset.mul_sum]
    _ = icBranch rad ic (N + 1) * fluoYield rad ic N + radBranch rad ic (N + 1) := by
        rw [fluoYield, emitYield_succ_self]
    _ = radBranch rad ic (N + 1) + icBranch rad ic (N + 1) * fluoYield rad ic N := by
        rw [add_comm]

theorem upperYield_succ {rad ic : ℕ → ℝ} {N : ℕ} (_h : RateData rad ic (N + 1)) :
    upperYield rad ic (N + 1) =
      radBranch rad ic (N + 1) + icBranch rad ic (N + 1) * upperYield rad ic N := by
  calc upperYield rad ic (N + 1)
      = (∑ x ∈ Finset.Icc 1 N, emitYield rad ic x (N + 1))
          + emitYield rad ic (N + 1) (N + 1) := by
        rw [upperYield, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    _ = (∑ x ∈ Finset.Icc 1 N, icBranch rad ic (N + 1) * emitYield rad ic x N)
          + emitYield rad ic (N + 1) (N + 1) := by
        rw [Finset.sum_congr rfl (fun x hx => emitYield_succ (Finset.mem_Icc.mp hx).2)]
    _ = icBranch rad ic (N + 1) * (∑ x ∈ Finset.Icc 1 N, emitYield rad ic x N)
          + emitYield rad ic (N + 1) (N + 1) := by
        rw [Finset.mul_sum]
    _ = icBranch rad ic (N + 1) * upperYield rad ic N + radBranch rad ic (N + 1) := by
        rw [upperYield, emitYield_succ_self]
    _ = radBranch rad ic (N + 1) + icBranch rad ic (N + 1) * upperYield rad ic N := by
        rw [add_comm]

theorem cascade_add_upperYield {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic N) :
    cascade rad ic 0 N + upperYield rad ic N = 1 := by
  have key : ∀ N, RateData rad ic N → cascade rad ic 0 N + upperYield rad ic N = 1 := by
    intro N
    induction N with
    | zero =>
        intro h
        rw [cascade_self, upperYield_zero, add_zero]
    | succ N ih =>
        intro h
        have hN : RateData rad ic N :=
          ⟨fun n hn => h.decay_pos n (Nat.le_succ_of_le hn), h.rad_nonneg, h.ic_nonneg⟩
        have hc : cascade rad ic 0 (Nat.succ N) =
            icBranch rad ic (Nat.succ N) * cascade rad ic 0 N := by
          rw [cascade_succ (i := 0) (N := N) (Nat.zero_le N), mul_comm]
        have hu : upperYield rad ic (Nat.succ N) =
            radBranch rad ic (Nat.succ N) + icBranch rad ic (Nat.succ N) * upperYield rad ic N :=
          upperYield_succ h
        have hstep : cascade rad ic 0 N + upperYield rad ic N = 1 := ih hN
        have hsum : radBranch rad ic (Nat.succ N) + icBranch rad ic (Nat.succ N) = 1 :=
          radBranch_add_icBranch (ne_of_gt (h.decay_pos (Nat.succ N) (le_refl _)))
        rw [hc, hu]
        calc icBranch rad ic (Nat.succ N) * cascade rad ic 0 N
              + (radBranch rad ic (Nat.succ N)
                + icBranch rad ic (Nat.succ N) * upperYield rad ic N)
            = radBranch rad ic (Nat.succ N)
              + icBranch rad ic (Nat.succ N) * (cascade rad ic 0 N + upperYield rad ic N) := by
              ring
          _ = radBranch rad ic (Nat.succ N) + icBranch rad ic (Nat.succ N) * 1 := by rw [hstep]
          _ = 1 := by rw [mul_one, hsum]
  exact key N h

theorem fluoYield_eq_one_sub_loss {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic N) :
    fluoYield rad ic N = 1 - icBranch rad ic 0 * cascade rad ic 0 N := by
  have hsplit : fluoYield rad ic N = emitYield rad ic 0 N + upperYield rad ic N :=
    fluoYield_eq_low_add_upper h
  have hcons : cascade rad ic 0 N + upperYield rad ic N = 1 := cascade_add_upperYield h
  have hsum : radBranch rad ic 0 + icBranch rad ic 0 = 1 :=
    radBranch_add_icBranch (ne_of_gt (h.decay_pos 0 (Nat.zero_le N)))
  have hic : icBranch rad ic 0 = 1 - radBranch rad ic 0 := by linarith
  have hupper : upperYield rad ic N = 1 - cascade rad ic 0 N := by linarith
  rw [hsplit, hupper]
  unfold emitYield
  rw [hic]
  ring

theorem fluoYield_eq_iff_rad_zero {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic (N + 1))
    (h1 : fluoYield rad ic N < 1) :
    fluoYield rad ic (N + 1) = fluoYield rad ic N ↔ rad (N + 1) = 0 := by
  have hrec := fluoYield_succ h
  have hsum : radBranch rad ic (N + 1) + icBranch rad ic (N + 1) = 1 :=
    radBranch_add_icBranch (ne_of_gt (h.decay_pos (N + 1) (le_refl _)))
  have hne : (1 : ℝ) - fluoYield rad ic N ≠ 0 := by linarith
  constructor
  · intro heq
    have hfac : radBranch rad ic (N + 1) * (1 - fluoYield rad ic N) = 0 := by
      nlinarith [hrec, hsum, heq]
    have hR0 : radBranch rad ic (N + 1) = 0 := (mul_eq_zero.mp hfac).resolve_right hne
    unfold radBranch at hR0
    exact (div_eq_zero_iff.mp hR0).resolve_right (ne_of_gt (h.decay_pos (N + 1) (le_refl _)))
  · intro hr0
    have hR0 : radBranch rad ic (N + 1) = 0 := by
      unfold radBranch
      rw [hr0]
      simp
    have hI : icBranch rad ic (N + 1) = 1 := by linarith
    rw [hrec, hR0, hI, zero_add, one_mul]

/-! ## The exact Kasha rule and Vavilov's rule -/

theorem kashaRule_iff_rad_zero {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic N) :
    KashaRule rad ic N ↔ ∀ i, 1 ≤ i → i ≤ N → rad i = 0 := by
  have key : ∀ N, RateData rad ic N →
      (KashaRule rad ic N ↔ ∀ i, 1 ≤ i → i ≤ N → rad i = 0) := by
    intro N
    induction N with
    | zero =>
        intro h
        constructor
        · intro _ i hi1 hiN
          omega
        · intro _
          exact upperYield_zero rad ic
    | succ N ih =>
        intro h
        have hN : RateData rad ic N :=
          ⟨fun n hn => h.decay_pos n (Nat.le_succ_of_le hn), h.rad_nonneg, h.ic_nonneg⟩
        constructor
        · intro hK
          have hu : upperYield rad ic (Nat.succ N) = 0 := hK
          have hrec : upperYield rad ic (Nat.succ N) =
              radBranch rad ic (Nat.succ N)
                + icBranch rad ic (Nat.succ N) * upperYield rad ic N :=
            upperYield_succ h
          have hRnn : 0 ≤ radBranch rad ic (Nat.succ N) := radBranch_nonneg h (le_refl _)
          have hInn : 0 ≤ icBranch rad ic (Nat.succ N) := icBranch_nonneg h (le_refl _)
          have hUnn : 0 ≤ upperYield rad ic N := upperYield_nonneg hN
          have hR0 : radBranch rad ic (Nat.succ N) = 0 := by nlinarith
          have hI0 : icBranch rad ic (Nat.succ N) * upperYield rad ic N = 0 := by linarith
          have hrad : rad (Nat.succ N) = 0 := by
            unfold radBranch at hR0
            exact (div_eq_zero_iff.mp hR0).resolve_right
              (ne_of_gt (h.decay_pos (Nat.succ N) (le_refl _)))
          have hU0 : upperYield rad ic N = 0 := by
            by_contra hne
            have hicb : icBranch rad ic (Nat.succ N) = 0 :=
              (mul_eq_zero.mp hI0).resolve_right hne
            have hic0 : ic (Nat.succ N) = 0 := by
              unfold icBranch at hicb
              exact (div_eq_zero_iff.mp hicb).resolve_right
                (ne_of_gt (h.decay_pos (Nat.succ N) (le_refl _)))
            have hzero : decay rad ic (Nat.succ N) = 0 := by
              unfold decay
              rw [hrad, hic0]
              ring
            exact absurd hzero (ne_of_gt (h.decay_pos (Nat.succ N) (le_refl _)))
          have ihN := (ih hN).mp hU0
          intro i hi1 hiS
          rcases Nat.lt_or_eq_of_le hiS with hlt | heq
          · exact ihN i hi1 (Nat.le_of_lt_succ hlt)
          · rw [heq]
            exact hrad
        · intro hrad0
          have hR0 : radBranch rad ic (Nat.succ N) = 0 := by
            unfold radBranch
            rw [hrad0 (Nat.succ N) (Nat.succ_pos N) (le_refl _)]
            simp
          have hU0 : upperYield rad ic N = 0 :=
            (ih hN).mpr (fun j hj1 hjN => hrad0 j hj1 (le_trans hjN (Nat.le_succ N)))
          show upperYield rad ic (Nat.succ N) = 0
          rw [upperYield_succ h, hR0, zero_add, hU0, mul_zero]
  exact key N h

theorem kashaRule_of_rad_zero {rad ic : ℕ → ℝ} {N : ℕ} (_h : RateData rad ic N)
    (hzero : ∀ i, 1 ≤ i → i ≤ N → rad i = 0) : KashaRule rad ic N := by
  exact (kashaRule_iff_rad_zero _h).mpr hzero

theorem not_kashaRule_of_rad_pos {rad ic : ℕ → ℝ} {N i : ℕ} (h : RateData rad ic N)
    (h1 : 1 ≤ i) (h2 : i ≤ N) (hr : 0 < rad i) : ¬ KashaRule rad ic N := by
  intro hK
  exact absurd ((kashaRule_iff_rad_zero h).mp hK i h1 h2) (ne_of_gt hr)

theorem vavilovAt_iff_rad_zero {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic (N + 1))
    (h1 : fluoYield rad ic N < 1) : VavilovAt rad ic N ↔ rad (N + 1) = 0 :=
  fluoYield_eq_iff_rad_zero h h1

theorem kashaRule_iff_vavilovUpTo {rad ic : ℕ → ℝ} {N : ℕ} (h : RateData rad ic N)
    (hloss : 0 < ic 0) : KashaRule rad ic N ↔ VavilovUpTo rad ic N := by
  have h0lt : fluoYield rad ic 0 < 1 := by
    rw [fluoYield_zero]
    unfold radBranch
    rw [div_lt_one (h.decay_pos 0 (Nat.zero_le N))]
    unfold decay
    linarith
  constructor
  · intro hK
    have hrad : ∀ j, 1 ≤ j → j ≤ N → rad j = 0 := (kashaRule_iff_rad_zero h).mp hK
    intro i hi
    have hR : RateData rad ic (i + 1) :=
      ⟨fun n hn => h.decay_pos n (le_trans hn (Nat.succ_le_of_lt hi)), h.rad_nonneg, h.ic_nonneg⟩
    have hR0 : radBranch rad ic (i + 1) = 0 := by
      unfold radBranch
      rw [hrad (i + 1) (Nat.succ_pos i) (Nat.succ_le_of_lt hi), zero_div]
    have hI : icBranch rad ic (i + 1) = 1 := by
      have hsum := radBranch_add_icBranch (rad := rad) (ic := ic) (n := i + 1)
        (ne_of_gt (hR.decay_pos (i + 1) (le_refl _)))
      linarith
    show fluoYield rad ic (i + 1) = fluoYield rad ic i
    rw [fluoYield_succ hR, hR0, zero_add, hI, one_mul]
  · intro hV
    have hchain : ∀ i, i ≤ N → fluoYield rad ic i = fluoYield rad ic 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          exact (hV k (Nat.lt_of_succ_le hk)).trans (ih (Nat.le_of_succ_le hk))
    have hrad : ∀ j, 1 ≤ j → j ≤ N → rad j = 0 := by
      intro j hj1 hjN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hk : k < N := by omega
      have hR : RateData rad ic (k + 1) :=
        ⟨fun n hn => h.decay_pos n (le_trans hn (Nat.succ_le_of_lt hk)), h.rad_nonneg, h.ic_nonneg⟩
      have hlt : fluoYield rad ic k < 1 := by
        rw [hchain k (le_of_lt hk)]
        exact h0lt
      exact (vavilovAt_iff_rad_zero hR hlt).mp (hV k hk)
    exact (kashaRule_iff_rad_zero h).mpr hrad

/-! ## The four adjudication rows -/

theorem kashaRule_not_implies_vavilovAt : KashaNotVavilovStatement := by
  have hR : RateData (fun n => if n = 1 then (0 : ℝ) else 1) (fun _ => 1) 2 := by
    refine ⟨fun n hn => ?_, fun n => ?_, fun n => ?_⟩
    · interval_cases n <;> norm_num [decay]
    · by_cases hn : n = 1
      · subst hn
        norm_num
      · simp [hn]
    · norm_num
  have hR1 : RateData (fun n => if n = 1 then (0 : ℝ) else 1) (fun _ => 1) 1 :=
    rateDataMono hR (by norm_num)
  refine ⟨fun n => if n = 1 then (0 : ℝ) else 1, fun _ => 1, hR, ?_, ?_, ?_⟩
  · exact kashaRule_of_rad_zero hR1 fun i hi1 hi2 => by
      have hi : i = 1 := by omega
      subst hi
      norm_num
  · intro hV
    have h1 : fluoYield (fun n => if n = 1 then (0 : ℝ) else 1) (fun _ => 1) 1 = 1 / 2 := by
      norm_num [fluoYield, emitYield, cascade, radBranch, icBranch, decay,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
        Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
    have h2 : fluoYield (fun n => if n = 1 then (0 : ℝ) else 1) (fun _ => 1) 2 = 3 / 4 := by
      norm_num [fluoYield, emitYield, cascade, radBranch, icBranch, decay,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
        Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
    have hV' : fluoYield (fun n => if n = 1 then (0 : ℝ) else 1) (fun _ => 1) (1 + 1) =
        fluoYield (fun n => if n = 1 then (0 : ℝ) else 1) (fun _ => 1) 1 := hV
    rw [h1, h2] at hV'
    norm_num at hV'
  · norm_num

theorem vavilovAt_not_implies_kashaRule : VavilovNotKashaStatement := by
  have hR : RateData (fun n => if n = 2 then (0 : ℝ) else 1) (fun _ => 1) 2 := by
    refine ⟨fun n hn => ?_, fun n => ?_, fun n => ?_⟩
    · interval_cases n <;> norm_num [decay]
    · by_cases hn : n = 2
      · subst hn
        norm_num
      · simp [hn]
    · norm_num
  have hR1 : RateData (fun n => if n = 2 then (0 : ℝ) else 1) (fun _ => 1) 1 :=
    rateDataMono hR (by norm_num)
  refine ⟨fun n => if n = 2 then (0 : ℝ) else 1, fun _ => 1, hR, ?_, ?_, ?_⟩
  · have h1 : fluoYield (fun n => if n = 2 then (0 : ℝ) else 1) (fun _ => 1) 1 = 3 / 4 := by
      norm_num [fluoYield, emitYield, cascade, radBranch, icBranch, decay,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
        Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
    have h2 : fluoYield (fun n => if n = 2 then (0 : ℝ) else 1) (fun _ => 1) 2 = 3 / 4 := by
      norm_num [fluoYield, emitYield, cascade, radBranch, icBranch, decay,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
        Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
    show fluoYield (fun n => if n = 2 then (0 : ℝ) else 1) (fun _ => 1) (1 + 1) =
      fluoYield (fun n => if n = 2 then (0 : ℝ) else 1) (fun _ => 1) 1
    rw [h1, h2]
  · have hpos1 : 0 < (fun n => if n = 2 then (0 : ℝ) else 1) 1 := by norm_num
    exact not_kashaRule_of_rad_pos (i := 1) hR1 (by norm_num) (by norm_num) hpos1
  · norm_num

theorem lossless_separates_kasha_vavilov : LosslessSeparationStatement := by
  have hR : RateData (fun _ : ℕ => (1 : ℝ)) (fun n => if n = 0 then (0 : ℝ) else 1) 1 := by
    refine ⟨fun n hn => ?_, fun n => ?_, fun n => ?_⟩
    · interval_cases n <;> norm_num [decay]
    · norm_num
    · by_cases hn : n = 0
      · subst hn
        norm_num
      · simp [hn]
  refine ⟨fun _ : ℕ => (1 : ℝ), fun n => if n = 0 then (0 : ℝ) else 1, hR, by norm_num, ?_, ?_⟩
  · intro i hi
    interval_cases i
    have h0 : fluoYield (fun _ : ℕ => (1 : ℝ))
        (fun n => if n = 0 then (0 : ℝ) else 1) 0 = 1 := by
      norm_num [fluoYield, emitYield, cascade, radBranch, icBranch, decay,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
        Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
    have h1 : fluoYield (fun _ : ℕ => (1 : ℝ))
        (fun n => if n = 0 then (0 : ℝ) else 1) 1 = 1 := by
      norm_num [fluoYield, emitYield, cascade, radBranch, icBranch, decay,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_Icc_succ_top,
        Finset.sum_singleton, Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
    show fluoYield (fun _ : ℕ => (1 : ℝ)) (fun n => if n = 0 then (0 : ℝ) else 1) (0 + 1) =
      fluoYield (fun _ : ℕ => (1 : ℝ)) (fun n => if n = 0 then (0 : ℝ) else 1) 0
    rw [h0, h1]
  · have hpos1 : 0 < (fun _ : ℕ => (1 : ℝ)) 1 := by norm_num
    exact not_kashaRule_of_rad_pos (i := 1) hR (by norm_num) (by norm_num) hpos1

theorem equiv_under_loss : EquivUnderLossStatement := by
  intro rad ic N h h0
  exact kashaRule_iff_vavilovUpTo h h0

/-! ## Nontriviality: the exact rule is realized at a positive level -/

theorem nontrivial_witness : NontrivialityStatement := by
  have hR : RateData (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) (fun _ : ℕ => 1) 1 := by
    refine ⟨fun n hn => ?_, fun n => ?_, fun n => by norm_num⟩
    · interval_cases n <;> norm_num [decay]
    · split_ifs <;> norm_num
  refine ⟨fun n : ℕ => if n = 0 then (1 : ℝ) else 0, fun _ : ℕ => 1, hR, ?_, ?_⟩
  · exact kashaRule_of_rad_zero hR (fun i hi1 hiN => by
      have hi : i = 1 := by omega
      subst hi
      simp)
  · norm_num

/-- The two independence witnesses use genuinely different radiative ladders:
    level 1 is nonradiative in the first witness and radiative in the second. -/
theorem witnesses_are_distinct :
    (fun n : ℕ => if n = 1 then (0 : ℝ) else 1) 1 ≠
      (fun n : ℕ => if n = 2 then (0 : ℝ) else 1) 1 := by
  norm_num

end KashaVavilov

/-
  Theory.lean -- entry point for TH-000033 (Kasha-Vavilov Rule)
  Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0.

  The primary theorem is exactly the card's four-part adjudication: two
  pointwise independence witnesses with loss at the lowest level, the iff under
  a positive lowest-level internal-conversion rate, and separation at the
  lossless boundary.  All premises are explicit in the statement or in the
  `RateData` bundle; nothing is hidden in a definition.
-/

set_option maxHeartbeats 0

noncomputable section

namespace KashaVavilov

theorem kashaNotVavilovStatement : KashaNotVavilovStatement :=
  kashaRule_not_implies_vavilovAt

theorem vavilovNotKashaStatement : VavilovNotKashaStatement :=
  vavilovAt_not_implies_kashaRule

theorem equivUnderLossStatement : EquivUnderLossStatement := equiv_under_loss

theorem losslessSeparationStatement : LosslessSeparationStatement :=
  lossless_separates_kasha_vavilov

theorem nontrivialityStatement : NontrivialityStatement := nontrivial_witness

/-- The card's four-part adjudication, with no extra conjunct. -/
theorem kashaVavilovAdjudication : AdjudicationStatement :=
  ⟨kashaRule_not_implies_vavilovAt, vavilovAt_not_implies_kashaRule,
    equiv_under_loss, lossless_separates_kasha_vavilov⟩

end KashaVavilov
