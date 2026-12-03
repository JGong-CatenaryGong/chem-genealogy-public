/-
  ChemRelation — Proofs for the relation probe between TH-000002 (Conical
  Intersection) and TH-000033 (Kasha–Vavilov Rule).

  All results below are conditional on the explicit bridge structures of
  `Definitions.lean`; no custom axiom is introduced and no `sorry` is used.

  Main mathematical contents / 主要内容:
  * the range bound of the Kasha–Vavilov yields: under `RateData`, the
    branching probabilities, the cascade, the emission contributions, the
    upper-level yield and the total fluorescence yield all lie in $[0,1]$
    (`radBranch_le_one`, `icBranch_le_one`, `cascade_le_one`,
    `emitYield_le_one`, `upperYield_le_one`, `fluoYield_le_one`);
  * the CI gap is unbounded (`gap_unbounded`);
  * consequently no scale-proportional identification of the CI gap with a
    Kasha yield can hold for arbitrary bridge functions satisfying `RateData`
    (`no_bounded_bridge`, `no_kasha_upper_bridge`, `no_kasha_fluo_bridge`);
  * the formal mixing-factor bridge makes the Kasha upper-level yield equal to
    the CI mixing factor $4b^2/\mathrm{gap}^2$
    (`mixingUpper_eq_mixingFactor`), with the exact zero-locus relation
    `mixingUpper = 0 ↔ b = 0` (`mixingUpper_eq_zero_iff`);
  * CI degeneracy implies the Kasha rule under that bridge
    (`ci_degenerate_implies_kasha`), but the converse fails
    (`kasha_not_implies_ci_degenerate`);
  * concrete nonempty witnesses on both sides.

  The two no-go theorems are the formal evidence that the C3 bridge class
  cannot support a `resultEquivalence`.  The mixing-factor identity is a
  *mathematical coincidence*: the same dimensionless ratio appears in the two
  interfaces, but the rate–energy identification has no card source and is not
  unit-coherent without an arbitrary rate constant.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

/-! ### Branch, cascade and yield bounds -/

/-- The radiative branching probability is at most `1` under `RateData`. -/
theorem radBranch_le_one {rad ic : ℕ → ℝ} {N n : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hn : n ≤ N) :
    KashaVavilov.radBranch rad ic n ≤ 1 := by
  unfold KashaVavilov.radBranch
  exact (div_le_one (h.decay_pos n hn)).mpr
    (by unfold KashaVavilov.decay; linarith [h.ic_nonneg n])

/-- The internal-conversion branching probability is at most `1` under
`RateData`. -/
theorem icBranch_le_one {rad ic : ℕ → ℝ} {N n : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hn : n ≤ N) :
    KashaVavilov.icBranch rad ic n ≤ 1 := by
  unfold KashaVavilov.icBranch
  exact (div_le_one (h.decay_pos n hn)).mpr
    (by unfold KashaVavilov.decay; linarith [h.rad_nonneg n])

/-- The nonradiative cascade factor is at most `1` under `RateData`. -/
theorem cascade_le_one {rad ic : ℕ → ℝ} {N i : ℕ}
    (h : KashaVavilov.RateData rad ic N) (_hi : i ≤ N) :
    KashaVavilov.cascade rad ic i N ≤ 1 := by
  unfold KashaVavilov.cascade
  exact Finset.prod_le_one₀
    (fun j hj => KashaVavilov.icBranch_nonneg h (Finset.mem_Icc.mp hj).2)
    (fun j hj => icBranch_le_one h (Finset.mem_Icc.mp hj).2)

/-- Each emission contribution is at most `1` under `RateData`. -/
theorem emitYield_le_one {rad ic : ℕ → ℝ} {N i : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hi : i ≤ N) :
    KashaVavilov.emitYield rad ic i N ≤ 1 := by
  unfold KashaVavilov.emitYield
  have h1 : KashaVavilov.radBranch rad ic i ≤ 1 := radBranch_le_one h hi
  have h2 : KashaVavilov.cascade rad ic i N ≤ 1 := cascade_le_one h hi
  have h3 : 0 ≤ KashaVavilov.cascade rad ic i N :=
    KashaVavilov.cascade_nonneg h hi
  have h4 : (0 : ℝ) ≤ 1 := by norm_num
  simpa using mul_le_mul h1 h2 h3 h4

/-- The upper-level yield is at most `1` under `RateData`. -/
theorem upperYield_le_one {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) :
    KashaVavilov.upperYield rad ic N ≤ 1 := by
  have hsum := KashaVavilov.cascade_add_upperYield h
  have hc : 0 ≤ KashaVavilov.cascade rad ic 0 N :=
    KashaVavilov.cascade_nonneg h (Nat.zero_le N)
  linarith

/-- The total fluorescence yield is at most `1` under `RateData`. -/
theorem fluoYield_le_one {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) :
    KashaVavilov.fluoYield rad ic N ≤ 1 := by
  have hsub := KashaVavilov.fluoYield_eq_one_sub_loss h
  have h0 : 0 ≤ KashaVavilov.icBranch rad ic 0 :=
    KashaVavilov.icBranch_nonneg h (Nat.zero_le N)
  have hc : 0 ≤ KashaVavilov.cascade rad ic 0 N :=
    KashaVavilov.cascade_nonneg h (Nat.zero_le N)
  have hmul : 0 ≤ KashaVavilov.icBranch rad ic 0 *
      KashaVavilov.cascade rad ic 0 N := mul_nonneg h0 hc
  linarith

/-! ### The CI gap is unbounded -/

/-- The CI energy gap is unbounded above: for every real `M` there is a
two-state Hamiltonian whose gap exceeds `M`. -/
theorem gap_unbounded (M : ℝ) : ∃ a b d : ℝ, M < CI.gap a b d := by
  refine ⟨M + 1, 0, 0, ?_⟩
  rw [CI.gap_eq_sqrt]
  have hsq : ((M + 1 - 0) ^ 2 + 4 * (0 : ℝ) ^ 2) = (M + 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  have hle : M + 1 ≤ |M + 1| := le_abs_self _
  linarith

/-! ### No scale-proportional identification with a bounded Kasha yield -/

/-- **Abstract range obstruction.**  No nonzero multiple of a bounded
observable can equal the CI gap for all CI parameter triples. -/
theorem no_bounded_bridge (B : BoundedBridge) :
    ¬ BoundedBridgePremise B := by
  rintro ⟨hscale, hid⟩
  obtain ⟨a, b, d, hgt⟩ := gap_unbounded |B.scale|
  have hle : B.scale * B.value a b d ≤ |B.scale| := by
    have h1 : B.scale ≤ |B.scale| := le_abs_self B.scale
    have h2 : B.value a b d ≤ 1 := B.value_le_one a b d
    have h3 : 0 ≤ B.value a b d := B.value_nonneg a b d
    have h4 : 0 ≤ |B.scale| := abs_nonneg B.scale
    nlinarith [mul_le_mul_of_nonneg_right h1 h3,
      mul_le_mul_of_nonneg_left h2 h4]
  have heq := hid a b d
  linarith

/-- **No upper-yield bridge.**  There is no candidate bridge, with arbitrary
parameter-dependent rate tables and level index satisfying `RateData`, for
which the CI gap is a nonzero multiple of the Kasha upper-level yield at every
CI parameter triple. -/
theorem no_kasha_upper_bridge (B : KashaBridge) :
    ¬ KashaUpperPremise B := by
  rintro ⟨hscale, hdata, hid⟩
  let B' : BoundedBridge := {
    scale := B.scale
    value := fun a b d => B.upperAt a b d
    value_nonneg := fun a b d =>
      KashaVavilov.upperYield_nonneg (hdata a b d)
    value_le_one := fun a b d => upperYield_le_one (hdata a b d) }
  exact no_bounded_bridge B' ⟨hscale, fun a b d => hid a b d⟩

/-- **No fluorescence-yield bridge.**  Same obstruction for the total
fluorescence yield. -/
theorem no_kasha_fluo_bridge (B : KashaBridge) :
    ¬ KashaFluoPremise B := by
  rintro ⟨hscale, hdata, hid⟩
  let B' : BoundedBridge := {
    scale := B.scale
    value := fun a b d => B.fluoAt a b d
    value_nonneg := fun a b d =>
      KashaVavilov.fluoYield_nonneg (hdata a b d)
    value_le_one := fun a b d => fluoYield_le_one (hdata a b d) }
  exact no_bounded_bridge B' ⟨hscale, fun a b d => hid a b d⟩

/-! ### The formal mixing-factor coincidence -/

/-- At `N = 1` the upper-level yield is exactly the level-`1` radiative
branching probability. -/
theorem upperYield_one (rad ic : ℕ → ℝ) :
    KashaVavilov.upperYield rad ic 1 = KashaVavilov.radBranch rad ic 1 := by
  unfold KashaVavilov.upperYield KashaVavilov.emitYield KashaVavilov.cascade
  rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by
    ext x
    simp]
  rw [Finset.sum_singleton]
  rw [show Finset.Icc (1 + 1) 1 = (∅ : Finset ℕ) by
    ext x
    simp]
  simp

/-- The level-`1` total decay rate under the mixing-factor bridge is
$\kappa$ times the squared CI gap. -/
theorem mixing_decay_one (κ a b d : ℝ) :
    KashaVavilov.decay (mixingRad κ a b d) (mixingIc κ a b d) 1 =
      κ * CI.gap a b d ^ 2 := by
  have h : KashaVavilov.decay (mixingRad κ a b d) (mixingIc κ a b d) 1 =
      κ * (4 * b ^ 2) + κ * ((a - d) ^ 2) := by
    simp [KashaVavilov.decay, mixingRad, mixingIc]
  rw [h, CI.gap_sq]
  ring

/-- **Admissibility of the formal bridge.**  Away from the CI degeneracy and
for a positive rate constant, the mixing-factor rate table satisfies the
Kasha–Vavilov `RateData` premise at `N = 1`. -/
theorem mixing_rateData (κ a b d : ℝ) (hκ : 0 < κ) (hgap : CI.gap a b d ≠ 0) :
    KashaVavilov.RateData (mixingRad κ a b d) (mixingIc κ a b d) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    interval_cases n
    · norm_num [KashaVavilov.decay, mixingRad, mixingIc]
    · rw [mixing_decay_one]
      exact mul_pos hκ
        (pow_pos (lt_of_le_of_ne (CI.gap_nonneg a b d) (Ne.symm hgap)) 2)
  · intro n
    by_cases hn : n = 1
    · subst hn
      simp [mixingRad]
      positivity
    · simp [mixingRad, hn]
  · intro n
    by_cases hn : n = 1
    · subst hn
      simp [mixingIc]
      positivity
    · simp [mixingIc, hn]

/-- **Mixing-factor identity.**  Away from the CI degeneracy and for a nonzero
rate constant $\kappa$, the Kasha upper-level yield at `N = 1` under the formal
bridge equals the CI mixing factor $4b^2/\mathrm{gap}^2$.

The right-hand side is independent of $\kappa$: the common rate constant
cancels because both channels are multiplied by it. -/
theorem mixingUpper_eq_mixingFactor (κ a b d : ℝ) (hκ : κ ≠ 0)
    (hgap : CI.gap a b d ≠ 0) :
    mixingUpper κ a b d = 4 * b ^ 2 / CI.gap a b d ^ 2 := by
  unfold mixingUpper
  rw [upperYield_one]
  unfold KashaVavilov.radBranch
  rw [mixing_decay_one]
  have hg : CI.gap a b d ^ 2 ≠ 0 := pow_ne_zero 2 hgap
  simp [mixingRad]
  field_simp [hκ, hg]

/-- A concrete nondegenerate CI instance with an admissible mixing-factor rate
table: $(a,b,d)=(1,1,0)$ gives $\mathrm{gap}^2=5$ and `upperYield = 4/5`. -/
theorem mixing_witness :
    KashaVavilov.RateData (mixingRad 1 1 1 0) (mixingIc 1 1 1 0) 1 ∧
      mixingUpper 1 1 1 0 = 4 / 5 := by
  have hgap : CI.gap 1 1 0 ≠ 0 := by
    rw [CI.gap_eq_sqrt]
    positivity
  constructor
  · exact mixing_rateData 1 1 1 0 (by norm_num) hgap
  · rw [mixingUpper_eq_mixingFactor 1 1 1 0 (by norm_num) hgap]
    rw [CI.gap_sq]
    norm_num

/-- **Zero-locus coincidence.**  For every nonzero rate constant, the Kasha
upper-level yield under the mixing-factor bridge vanishes exactly when the CI
coupling vanishes.  This is the precise shared zero condition; the CI
degeneracy locus is strictly smaller (it also requires `a = d`). -/
theorem mixingUpper_eq_zero_iff (κ a b d : ℝ) (hκ : κ ≠ 0) :
    mixingUpper κ a b d = 0 ↔ b = 0 := by
  by_cases hgap : CI.gap a b d = 0
  · obtain ⟨had, hb⟩ := (CI.gap_eq_zero_iff a b d).mp hgap
    subst hb
    unfold mixingUpper
    rw [upperYield_one]
    unfold KashaVavilov.radBranch mixingRad mixingIc KashaVavilov.decay
    simp [had]
  · rw [mixingUpper_eq_mixingFactor κ a b d hκ hgap]
    constructor
    · intro h
      have h4 : 4 * b ^ 2 = 0 := by
        by_contra hne
        exact (div_ne_zero hne (pow_ne_zero 2 hgap)) h
      nlinarith [sq_nonneg b]
    · intro hb
      subst hb
      simp

/-- **One-way logical consequence.**  Under the mixing-factor bridge, CI
degeneracy implies the Kasha rule at `N = 1`.  The implication is not an
equivalence: it only captures the vanishing of the coupling. -/
theorem ci_degenerate_implies_kasha (κ : ℝ) {a b d : ℝ}
    (hκ : κ ≠ 0) (h : CI.gap a b d = 0) :
    KashaVavilov.KashaRule (mixingRad κ a b d) (mixingIc κ a b d) 1 := by
  unfold KashaVavilov.KashaRule
  exact (mixingUpper_eq_zero_iff κ a b d hκ).mpr
    ((CI.gap_eq_zero_iff a b d).mp h).2

/-- **Failure of the converse.**  For every nonzero rate constant there is a
CI instance with nonzero gap for which the Kasha rule holds at `N = 1`: the
coupling vanishes but the diagonal splitting does not. -/
theorem kasha_not_implies_ci_degenerate (κ : ℝ) (hκ : κ ≠ 0) :
    ∃ a b d : ℝ,
      KashaVavilov.KashaRule (mixingRad κ a b d) (mixingIc κ a b d) 1 ∧
        CI.gap a b d ≠ 0 := by
  refine ⟨1, 0, 0, ?_, ?_⟩
  · unfold KashaVavilov.KashaRule
    exact (mixingUpper_eq_zero_iff κ 1 0 0 hκ).mpr rfl
  · rw [CI.gap_eq_sqrt]
    norm_num

/-! ### Concrete nonempty witnesses -/

/-- The degenerate CI point: zero diagonal splitting and zero coupling. -/
theorem left_degenerate_witness : CI.gap 0 0 0 = 0 :=
  (CI.gap_eq_zero_iff 0 0 0).mpr ⟨rfl, rfl⟩

/-- A nondegenerate CI point with gap `2`. -/
theorem left_nonzero_witness : CI.gap 0 1 0 = 2 := by
  rw [CI.gap_eq_sqrt]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]

/-- A rate table realising the Kasha rule at `N = 1`: level `1` is dark
(`rad 1 = 0`) and every level has unit internal conversion. -/
def kashaZeroRad : ℕ → ℝ := fun n => if n = 1 then 0 else 1

/-- Companion internal-conversion table for `kashaZeroRad`. -/
def kashaZeroIc : ℕ → ℝ := fun _ => 1

/-- Rate-data check for the dark-level witness. -/
theorem kashaZero_rateData :
    KashaVavilov.RateData kashaZeroRad kashaZeroIc 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    interval_cases n <;>
      norm_num [KashaVavilov.decay, kashaZeroRad, kashaZeroIc]
  · intro n
    by_cases hn : n = 1
    · subst hn; norm_num [kashaZeroRad]
    · simp [kashaZeroRad, hn]
  · intro n
    norm_num [kashaZeroIc]

/-- The dark-level witness satisfies the exact Kasha rule at `N = 1`. -/
theorem kashaZero_rule :
    KashaVavilov.KashaRule kashaZeroRad kashaZeroIc 1 := by
  unfold KashaVavilov.KashaRule
  rw [upperYield_one]
  unfold KashaVavilov.radBranch KashaVavilov.decay
  norm_num [kashaZeroRad, kashaZeroIc]

/-- A rate table attaining the upper bound `upperYield = 1` at `N = 1`. -/
def kashaOneRad : ℕ → ℝ := fun _ => 1

/-- Companion internal-conversion table for `kashaOneRad`: level `1` is
purely radiative. -/
def kashaOneIc : ℕ → ℝ := fun n => if n = 1 then 0 else 1

/-- Rate-data check for the unit-yield witness. -/
theorem kashaOne_rateData :
    KashaVavilov.RateData kashaOneRad kashaOneIc 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    interval_cases n <;>
      norm_num [KashaVavilov.decay, kashaOneRad, kashaOneIc]
  · intro n
    norm_num [kashaOneRad]
  · intro n
    by_cases hn : n = 1
    · subst hn; norm_num [kashaOneIc]
    · simp [kashaOneIc, hn]

/-- The unit-yield witness attains `upperYield = 1`. -/
theorem kashaOne_upper :
    KashaVavilov.upperYield kashaOneRad kashaOneIc 1 = 1 := by
  rw [upperYield_one]
  unfold KashaVavilov.radBranch KashaVavilov.decay
  norm_num [kashaOneRad, kashaOneIc]

/-- The zero-yield value is realisable and the unit bound is sharp. -/
theorem kasha_zero_and_one_witness :
    (KashaVavilov.upperYield kashaZeroRad kashaZeroIc 1 = 0) ∧
      (KashaVavilov.upperYield kashaOneRad kashaOneIc 1 = 1) := by
  refine ⟨?_, kashaOne_upper⟩
  exact kashaZero_rule

end ChemRelation
