/-
  ChemRelation — Proofs.lean
  Formal proofs connecting:
    Left  : TH-000033 v3 — Kasha-Vavilov Rule (`KashaVavilov`, sub_898aeef261bd6266d3eab5ae)
    Right : TH-000032 v3 — Kasha Rule (`Kasha`, sub_2ea1981f55bf59d5148861d8)

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.

  Proof architecture:
  1. Bidirectional symbol-mapping lemmas (`toLevelSystem_aligned`, `extendRateData`,
     `extend_aligned`, `totalDecay_eq_decay`, `emissionContribution_eq_radBranch`,
     `isLowestEmitting_zero_iff`).
  2. Quantitative cascade-screening comparison (`icBranch_le_one`, `cascade_le_one`,
     `emitYield_le_radBranch`, `right_upperYield_zero_eq_sum_radBranch`,
     `kv_upperYield_le_kasha_upperYield`, `kv_upperYield_le_one`, exact agreement
     at `N = 0, 1`, and strict gap `3/4 < 1` on `Kasha.Examples.uniformSystem 3`).
  3. Zero-set equivalence under BP1 alone (`kashaRule_iff_right_upperYield_eq_zero`),
     arbitrary lowest-emitting-level characterization
     (`kashaRule_iff_zero_and_kashaBehavior`, `vavilovUpTo_iff_zero_and_kashaBehavior`),
     Kasha ↔ Kasha equivalence under `KashaBridge` (`kashaRule_iff_kashaBehavior_zero`),
     lossless-safe implication (`kashaBehavior_zero_implies_vavilovUpTo`), and the
     full 4-way equivalence under `bridgePremise` (`full_equivalence`), directly
     invoking both endpoints' primary declarations
     (`KashaVavilov.kashaVavilovAdjudication` and
     `Kasha.LevelSystem.upperYield_eq_zero_iff`).
  4. Concrete non-empty witnesses (`kashaSystem`, `antiKashaSystem`, `uniformSystem 3`)
     and sharp boundary/exclusion theorems showing necessity of BP2 (`0 < rad 0`),
     BP3 (`0 < ic 0`), and closed `VavilovUpTo` vs one-step `VavilovAt`.
-/
import Definitions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators

namespace ChemRelation

/-! ### 1. Bidirectional symbol-mapping & alignment lemmas -/

theorem toLevelSystem_aligned {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) :
    RateTableAlignment rad ic N (toLevelSystem h) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem extendRateData {N : ℕ} (L : Kasha.LevelSystem (N + 1)) :
    KashaVavilov.RateData (extendRad L) (extendIc L) N := by
  refine ⟨fun n hn => ?_, fun n => ?_, fun n => ?_⟩
  · have hlt : n < N + 1 := Nat.lt_succ_of_le hn
    unfold KashaVavilov.decay extendRad extendIc
    simp only [hlt, ↓reduceDIte]
    exact L.total_pos ⟨n, hlt⟩
  · unfold extendRad
    split_ifs with hlt
    · exact L.rad_nonneg ⟨n, hlt⟩
    · norm_num
  · unfold extendIc
    split_ifs with hlt
    · exact L.ic_nonneg ⟨n, hlt⟩
    · norm_num

theorem extend_aligned {N : ℕ} (L : Kasha.LevelSystem (N + 1)) :
    RateTableAlignment (extendRad L) (extendIc L) N L := by
  constructor
  · intro n
    unfold extendRad
    simp [n.2]
  · intro n
    unfold extendIc
    simp [n.2]

theorem totalDecay_eq_decay {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hA : RateTableAlignment rad ic N L) (n : Fin (N + 1)) :
    L.totalDecay n = KashaVavilov.decay rad ic n.1 := by
  unfold Kasha.LevelSystem.totalDecay KashaVavilov.decay
  rw [hA.1 n, hA.2 n]

theorem emissionContribution_eq_radBranch {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hA : RateTableAlignment rad ic N L) (n : Fin (N + 1)) :
    L.emissionContribution n = KashaVavilov.radBranch rad ic n.1 := by
  unfold Kasha.LevelSystem.emissionContribution KashaVavilov.radBranch
  rw [hA.1 n, totalDecay_eq_decay hA n]

theorem upper_rad_zero_iff_fin {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hA : RateTableAlignment rad ic N L) :
    (∀ i, 1 ≤ i → i ≤ N → rad i = 0) ↔ (∀ n : Fin (N + 1), (0 : Fin (N + 1)) < n → L.rad n = 0) := by
  constructor
  · intro h n hn
    rw [hA.1 n]
    have h1 : 1 ≤ n.1 := by
      have : (0 : ℕ) < n.1 := hn
      omega
    exact h n.1 h1 (Nat.le_of_lt_succ n.2)
  · intro h i hi1 hiN
    have hlt : i < N + 1 := Nat.lt_succ_of_le hiN
    have hpos : (0 : Fin (N + 1)) < ⟨i, hlt⟩ := by
      change (0 : ℕ) < i
      omega
    have hr := h ⟨i, hlt⟩ hpos
    rw [hA.1 ⟨i, hlt⟩] at hr
    exact hr

theorem isLowestEmitting_zero_iff {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hA : RateTableAlignment rad ic N L) :
    L.IsLowestEmitting 0 ↔ rad 0 ≠ 0 := by
  unfold Kasha.LevelSystem.IsLowestEmitting
  constructor
  · intro h
    have h0 := h.1
    rw [hA.1 0] at h0
    exact h0
  · intro hne
    refine ⟨?_, fun n hn => absurd hn (not_lt_of_ge (Fin.zero_le n))⟩
    rw [hA.1 0]
    exact hne

theorem isLowestEmitting_zero_of_lowestLevelEmits {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hA : RateTableAlignment rad ic N L)
    (hE : LowestLevelEmits rad) :
    L.IsLowestEmitting 0 :=
  (isLowestEmitting_zero_iff hA).mpr (ne_of_gt hE)

/-! ### 2. Quantitative cascade-screening comparison -/

theorem icBranch_le_one {rad ic : ℕ → ℝ} {N n : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hn : n ≤ N) :
    KashaVavilov.icBranch rad ic n ≤ 1 := by
  unfold KashaVavilov.icBranch KashaVavilov.decay
  exact (div_le_one (h.decay_pos n hn)).mpr (le_add_of_nonneg_left (h.rad_nonneg n))

theorem cascade_le_one {rad ic : ℕ → ℝ} {N i : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hi : i ≤ N) :
    KashaVavilov.cascade rad ic i N ≤ 1 := by
  induction N with
  | zero =>
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      rw [KashaVavilov.cascade_self]
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · have hik : i ≤ k := Nat.le_of_lt_succ hlt
        have hk : KashaVavilov.RateData rad ic k := KashaVavilov.rateDataMono h (Nat.le_succ k)
        rw [KashaVavilov.cascade_succ hik]
        have hic_le : KashaVavilov.icBranch rad ic (k + 1) ≤ 1 := icBranch_le_one h (le_refl _)
        have hcas_nn : 0 ≤ KashaVavilov.cascade rad ic i k := KashaVavilov.cascade_nonneg hk hik
        have hcas_le : KashaVavilov.cascade rad ic i k ≤ 1 := ih hk hik
        have hic_nn : 0 ≤ KashaVavilov.icBranch rad ic (k + 1) := KashaVavilov.icBranch_nonneg h (le_refl _)
        nlinarith
      · rw [KashaVavilov.cascade_self]

theorem emitYield_le_radBranch {rad ic : ℕ → ℝ} {N i : ℕ}
    (h : KashaVavilov.RateData rad ic N) (hi : i ≤ N) :
    KashaVavilov.emitYield rad ic i N ≤ KashaVavilov.radBranch rad ic i := by
  unfold KashaVavilov.emitYield
  exact mul_le_of_le_one_right (KashaVavilov.radBranch_nonneg h hi) (cascade_le_one h hi)

theorem right_upperYield_zero_eq_sum_radBranch {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hA : RateTableAlignment rad ic N L) :
    L.upperYield 0 = ∑ i ∈ Finset.Icc 1 N, KashaVavilov.radBranch rad ic i := by
  unfold Kasha.LevelSystem.upperYield
  refine Finset.sum_bij (fun (n : Fin (N + 1)) _ => n.1) ?_ ?_ ?_ ?_
  · intro n hn
    have hlt : (0 : Fin (N + 1)) < n := Kasha.mem_upperLevels.mp hn
    have h0 : 0 < n.1 := hlt
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ n.2⟩
  · intro n₁ _ n₂ _ hEq
    exact Fin.ext hEq
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    have hlt : b < N + 1 := by omega
    refine ⟨⟨b, hlt⟩, Kasha.mem_upperLevels.mpr ?_, rfl⟩
    change (0 : ℕ) < b
    omega
  · intro n _
    exact emissionContribution_eq_radBranch hA n

/-- Universal cascade-screening bound: Left's cascade-weighted upper-level
emission yield never exceeds Right's unweighted sum of intrinsic emission
contributions, using only `RateData` and `RateTableAlignment` (BP1). -/
theorem kv_upperYield_le_kasha_upperYield {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (h : KashaVavilov.RateData rad ic N)
    (hA : RateTableAlignment rad ic N L) :
    KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 := by
  rw [right_upperYield_zero_eq_sum_radBranch hA]
  unfold KashaVavilov.upperYield
  exact Finset.sum_le_sum fun i hi => emitYield_le_radBranch h (Finset.mem_Icc.mp hi).2

/-- Left's cascade-weighted upper yield is always bounded by `1` (whereas Right's
unweighted `upperYield` grows unboundedly with `N`, e.g., `N/2` on
`Kasha.Examples.uniformSystem (N + 1)`). -/
theorem kv_upperYield_le_one {rad ic : ℕ → ℝ} {N : ℕ}
    (h : KashaVavilov.RateData rad ic N) :
    KashaVavilov.upperYield rad ic N ≤ 1 := by
  have hcons := KashaVavilov.cascade_add_upperYield h
  have hcnn := KashaVavilov.cascade_nonneg h (Nat.zero_le N)
  linarith

theorem kv_upperYield_eq_kasha_upperYield_at_zero {rad ic : ℕ → ℝ}
    {L : Kasha.LevelSystem 1} (hA : RateTableAlignment rad ic 0 L) :
    KashaVavilov.upperYield rad ic 0 = L.upperYield 0 := by
  rw [KashaVavilov.upperYield_zero, right_upperYield_zero_eq_sum_radBranch hA]
  simp

theorem kv_upperYield_eq_kasha_upperYield_at_one {rad ic : ℕ → ℝ}
    {L : Kasha.LevelSystem 2} (hA : RateTableAlignment rad ic 1 L) :
    KashaVavilov.upperYield rad ic 1 = L.upperYield 0 := by
  rw [right_upperYield_zero_eq_sum_radBranch hA]
  unfold KashaVavilov.upperYield
  simp [KashaVavilov.emitYield_self]

/-! ### 3. Zero-set, Kasha-only, and full 4-way equivalence theorems -/

/-- Under BP1 alone (`RateData` + `RateTableAlignment`, without requiring
`0 < rad 0` or `0 < ic 0`), Left's exact cascade Kasha rule and the vanishing
of Right's unweighted upper yield at level `0` have the exact same truth value. -/
theorem kashaRule_iff_right_upperYield_eq_zero {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (h : KashaVavilov.RateData rad ic N)
    (hA : RateTableAlignment rad ic N L) :
    KashaVavilov.KashaRule rad ic N ↔ L.upperYield 0 = 0 := by
  rw [KashaVavilov.kashaRule_iff_rad_zero h, upper_rad_zero_iff_fin hA,
    ← Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt L 0]

/-- General lowest-emitting-level characterization (arbitrary `s : Fin (N + 1)`
with `hs : L.IsLowestEmitting s`): Left's `KashaRule rad ic N` holds iff `s = 0`
AND Right's `L.KashaBehavior s` holds. -/
theorem kashaRule_iff_zero_and_kashaBehavior {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (h : KashaVavilov.RateData rad ic N)
    (hA : RateTableAlignment rad ic N L) (s : Fin (N + 1)) (hs : L.IsLowestEmitting s) :
    KashaVavilov.KashaRule rad ic N ↔ (s = 0 ∧ L.KashaBehavior s) := by
  constructor
  · intro hK
    have hrad : ∀ i, 1 ≤ i → i ≤ N → rad i = 0 := (KashaVavilov.kashaRule_iff_rad_zero h).mp hK
    have hs0 : s = 0 := by
      by_contra hne
      have h1 : 1 ≤ s.1 := by
        have : s.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
        omega
      have hr0 : rad s.1 = 0 := hrad s.1 h1 (Nat.le_of_lt_succ s.2)
      have hL0 : L.rad s = 0 := by rw [hA.1 s]; exact hr0
      exact hs.1 hL0
    refine ⟨hs0, ?_⟩
    subst hs0
    exact (Kasha.LevelSystem.kasha_criterion L 0 hs).mpr ((upper_rad_zero_iff_fin hA).mp hrad)
  · rintro ⟨rfl, hKB⟩
    have hradFin : ∀ n : Fin (N + 1), (0 : Fin (N + 1)) < n → L.rad n = 0 :=
      (Kasha.LevelSystem.kasha_criterion L 0 hs).mp hKB
    exact (KashaVavilov.kashaRule_iff_rad_zero h).mpr ((upper_rad_zero_iff_fin hA).mpr hradFin)

/-- Adding lowest-level loss (`0 < ic 0`) lifts the general `s` characterization
to Left's closed Vavilov rule `VavilovUpTo`, directly using Left's primary
adjudication theorem `KashaVavilov.kashaVavilovAdjudication`. -/
theorem vavilovUpTo_iff_zero_and_kashaBehavior {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (h : KashaVavilov.RateData rad ic N)
    (hA : RateTableAlignment rad ic N L) (hloss : LowestLevelLossy ic)
    (s : Fin (N + 1)) (hs : L.IsLowestEmitting s) :
    KashaVavilov.VavilovUpTo rad ic N ↔ (s = 0 ∧ L.KashaBehavior s) := by
  have hKV : KashaVavilov.KashaRule rad ic N ↔ KashaVavilov.VavilovUpTo rad ic N :=
    KashaVavilov.kashaVavilovAdjudication.2.2.1 rad ic N h hloss
  exact hKV.symm.trans (kashaRule_iff_zero_and_kashaBehavior h hA s hs)

/-- Under `KashaBridge` (BP1 + BP2, without needing `0 < ic 0`), Left's cascade
`KashaRule` is equivalent to Right's `KashaBehavior 0`, proved via both
endpoints' primary/card-level criteria. -/
theorem kashaRule_iff_kashaBehavior_zero {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hKB : KashaBridge rad ic N L) :
    KashaVavilov.KashaRule rad ic N ↔ L.KashaBehavior 0 := by
  have hs : L.IsLowestEmitting 0 :=
    isLowestEmitting_zero_of_lowestLevelEmits hKB.aligned hKB.lowest_emits
  have h1 : KashaVavilov.KashaRule rad ic N ↔ ∀ i, 1 ≤ i → i ≤ N → rad i = 0 :=
    KashaVavilov.kashaRule_iff_rad_zero hKB.rateData
  have h2 : (∀ i, 1 ≤ i → i ≤ N → rad i = 0) ↔ ∀ n : Fin (N + 1), (0 : Fin (N + 1)) < n → L.rad n = 0 :=
    upper_rad_zero_iff_fin hKB.aligned
  have h3 : (∀ n : Fin (N + 1), (0 : Fin (N + 1)) < n → L.rad n = 0) ↔ L.upperYield 0 = 0 :=
    (Kasha.LevelSystem.upperYield_eq_zero_iff L 0 hs).symm
  have h4 : L.upperYield 0 = 0 ↔ L.KashaBehavior 0 :=
    (Kasha.LevelSystem.kashaBehavior_iff_upperYield_eq_zero L 0 hs).symm
  exact h1.trans (h2.trans (h3.trans h4))

/-- Forward implication from Right's `KashaBehavior 0` to Left's `VavilovUpTo`:
holds under `KashaBridge` alone — even at the lossless boundary `ic 0 = 0`! -/
theorem kashaBehavior_zero_implies_vavilovUpTo {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hKB : KashaBridge rad ic N L)
    (hK : L.KashaBehavior 0) :
    KashaVavilov.VavilovUpTo rad ic N := by
  have hs : L.IsLowestEmitting 0 :=
    isLowestEmitting_zero_of_lowestLevelEmits hKB.aligned hKB.lowest_emits
  have hradFin : ∀ n : Fin (N + 1), (0 : Fin (N + 1)) < n → L.rad n = 0 :=
    (Kasha.LevelSystem.kasha_criterion L 0 hs).mp hK
  have hrad : ∀ j, 1 ≤ j → j ≤ N → rad j = 0 :=
    (upper_rad_zero_iff_fin hKB.aligned).mpr hradFin
  intro i hi
  have hR : KashaVavilov.RateData rad ic (i + 1) :=
    KashaVavilov.rateDataMono hKB.rateData (Nat.succ_le_of_lt hi)
  have hR0 : KashaVavilov.radBranch rad ic (i + 1) = 0 := by
    unfold KashaVavilov.radBranch
    rw [hrad (i + 1) (Nat.succ_pos i) (Nat.succ_le_of_lt hi), zero_div]
  have hI1 : KashaVavilov.icBranch rad ic (i + 1) = 1 := by
    have hsum := KashaVavilov.radBranch_add_icBranch (rad := rad) (ic := ic) (n := i + 1)
      (ne_of_gt (hR.decay_pos (i + 1) (le_refl _)))
    linarith
  show KashaVavilov.fluoYield rad ic (i + 1) = KashaVavilov.fluoYield rad ic i
  rw [KashaVavilov.fluoYield_succ hR, hR0, zero_add, hI1, one_mul]

/-- Full 4-way conditional equivalence + cascade-screening bound under
`bridgePremise` (`RateData`, BP1 `RateTableAlignment`, BP2 `LowestLevelEmits`,
BP3 `LowestLevelLossy`). Directly composes Left's primary declaration
`KashaVavilov.kashaVavilovAdjudication` with Right's primary declaration
`Kasha.LevelSystem.upperYield_eq_zero_iff` and
`Kasha.LevelSystem.kashaBehavior_iff_upperYield_eq_zero`. -/
theorem full_equivalence {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hB : bridgePremise rad ic N L) :
    (KashaVavilov.VavilovUpTo rad ic N ↔ KashaVavilov.KashaRule rad ic N) ∧
    (KashaVavilov.KashaRule rad ic N ↔ L.KashaBehavior 0) ∧
    (L.KashaBehavior 0 ↔ L.upperYield 0 = 0) ∧
    KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 := by
  have hs : L.IsLowestEmitting 0 :=
    isLowestEmitting_zero_of_lowestLevelEmits hB.aligned hB.lowest_emits
  have hKV : KashaVavilov.VavilovUpTo rad ic N ↔ KashaVavilov.KashaRule rad ic N :=
    (KashaVavilov.kashaVavilovAdjudication.2.2.1 rad ic N hB.rateData hB.lowest_lossy).symm
  have hKR : KashaVavilov.KashaRule rad ic N ↔ L.KashaBehavior 0 :=
    kashaRule_iff_kashaBehavior_zero hB.toKashaBridge
  have hRight : L.KashaBehavior 0 ↔ L.upperYield 0 = 0 :=
    Kasha.LevelSystem.kashaBehavior_iff_upperYield_eq_zero L 0 hs
  have hLe : KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 :=
    kv_upperYield_le_kasha_upperYield hB.rateData hB.aligned
  exact ⟨hKV, hKR, hRight, hLe⟩

theorem vavilovUpTo_iff_kashaBehavior_zero {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hB : bridgePremise rad ic N L) :
    KashaVavilov.VavilovUpTo rad ic N ↔ L.KashaBehavior 0 :=
  (full_equivalence hB).1.trans (full_equivalence hB).2.1

theorem vavilovUpTo_iff_right_upperYield_eq_zero {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hB : bridgePremise rad ic N L) :
    KashaVavilov.VavilovUpTo rad ic N ↔ L.upperYield 0 = 0 :=
  (vavilovUpTo_iff_kashaBehavior_zero hB).trans (full_equivalence hB).2.2.1

theorem not_vavilovUpTo_iff_exists_upper_rad {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hB : bridgePremise rad ic N L) :
    ¬ KashaVavilov.VavilovUpTo rad ic N ↔ ∃ n : Fin (N + 1), (0 : Fin (N + 1)) < n ∧ L.rad n ≠ 0 := by
  have hs : L.IsLowestEmitting 0 :=
    isLowestEmitting_zero_of_lowestLevelEmits hB.aligned hB.lowest_emits
  rw [vavilovUpTo_iff_kashaBehavior_zero hB]
  exact Kasha.LevelSystem.not_kashaBehavior_iff L 0 hs

/-! ### 4. Concrete witnesses & sharp boundary/exclusion proofs -/

/-- Witness 1 (Kasha-compliant): Right's `Kasha.Examples.kashaSystem`
(`N = 2`, `rad = (1, 0, 0)`, `ic = (1, 1, 1)`) satisfies `bridgePremise`. -/
theorem kashaSystem_bridgePremise :
    bridgePremise (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2
      Kasha.Examples.kashaSystem := by
  refine ⟨extendRateData Kasha.Examples.kashaSystem, extend_aligned Kasha.Examples.kashaSystem, ?_, ?_⟩
  · unfold LowestLevelEmits extendRad Kasha.Examples.kashaSystem
    norm_num
  · unfold LowestLevelLossy extendIc Kasha.Examples.kashaSystem
    norm_num

/-- On `Kasha.Examples.kashaSystem`, all four equivalent predicates hold and
every excitation level `0, 1, 2` has total fluorescence quantum yield `1/2`. -/
theorem kashaSystem_all_hold :
    bridgePremise (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2
      Kasha.Examples.kashaSystem ∧
    KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2 ∧
    KashaVavilov.KashaRule (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2 ∧
    Kasha.Examples.kashaSystem.KashaBehavior 0 ∧
    Kasha.Examples.kashaSystem.upperYield 0 = 0 ∧
    KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 0 = 1 / 2 ∧
    KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2 = 1 / 2 := by
  have hB := kashaSystem_bridgePremise
  have hKB : Kasha.Examples.kashaSystem.KashaBehavior 0 := Kasha.Examples.kashaSystem_kashaBehavior
  have hV : KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.kashaSystem)
      (extendIc Kasha.Examples.kashaSystem) 2 :=
    (vavilovUpTo_iff_kashaBehavior_zero hB).mpr hKB
  have hKR : KashaVavilov.KashaRule (extendRad Kasha.Examples.kashaSystem)
      (extendIc Kasha.Examples.kashaSystem) 2 :=
    (full_equivalence hB).1.mp hV
  have hf0 : KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem)
      (extendIc Kasha.Examples.kashaSystem) 0 = 1 / 2 := by
    rw [KashaVavilov.fluoYield_zero]
    unfold KashaVavilov.radBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.kashaSystem
    norm_num
  have hf2 : KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem)
      (extendIc Kasha.Examples.kashaSystem) 2 = 1 / 2 := by
    have h10 : KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem)
        (extendIc Kasha.Examples.kashaSystem) 1 =
        KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem)
        (extendIc Kasha.Examples.kashaSystem) 0 := hV 0 (by omega)
    have h21 : KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem)
        (extendIc Kasha.Examples.kashaSystem) 2 =
        KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem)
        (extendIc Kasha.Examples.kashaSystem) 1 := hV 1 (by omega)
    rw [h21, h10, hf0]
  exact ⟨hB, hV, hKR, hKB, Kasha.Examples.kashaSystem_upperYield, hf0, hf2⟩

/-- Witness 2 (Anti-Kasha): Right's `Kasha.Examples.antiKashaSystem`
(`N = 2`, `rad = (1, 1, 0)`, `ic = (1, 1, 1)`) satisfies `bridgePremise`. -/
theorem antiKashaSystem_bridgePremise :
    bridgePremise (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2
      Kasha.Examples.antiKashaSystem := by
  refine ⟨extendRateData Kasha.Examples.antiKashaSystem, extend_aligned Kasha.Examples.antiKashaSystem, ?_, ?_⟩
  · unfold LowestLevelEmits extendRad Kasha.Examples.antiKashaSystem
    norm_num
  · unfold LowestLevelLossy extendIc Kasha.Examples.antiKashaSystem
    norm_num

/-- On `Kasha.Examples.antiKashaSystem`: all four equivalent predicates fail
(`¬ VavilovUpTo`, `¬ KashaRule`, `¬ KashaBehavior 0`, `upperYield = 1/2`),
AND yet one-step `VavilovAt ... 1` HOLDS (`fluoYield 2 = 3/4 = fluoYield 1`),
identifying Right's `antiKashaSystem` directly with Left's row-2 witness! -/
theorem antiKashaSystem_all_fail_and_vavilovAt_holds :
    bridgePremise (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2
      Kasha.Examples.antiKashaSystem ∧
    ¬ KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2 ∧
    ¬ KashaVavilov.KashaRule (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2 ∧
    ¬ Kasha.Examples.antiKashaSystem.KashaBehavior 0 ∧
    Kasha.Examples.antiKashaSystem.upperYield 0 = 1 / 2 ∧
    KashaVavilov.upperYield (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2 = 1 / 2 ∧
    KashaVavilov.VavilovAt (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 1 := by
  have hB := antiKashaSystem_bridgePremise
  have hNK : ¬ Kasha.Examples.antiKashaSystem.KashaBehavior 0 :=
    Kasha.Examples.antiKashaSystem_not_kashaBehavior
  have hNV : ¬ KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.antiKashaSystem)
      (extendIc Kasha.Examples.antiKashaSystem) 2 :=
    fun hV => hNK ((vavilovUpTo_iff_kashaBehavior_zero hB).mp hV)
  have hNKR : ¬ KashaVavilov.KashaRule (extendRad Kasha.Examples.antiKashaSystem)
      (extendIc Kasha.Examples.antiKashaSystem) 2 :=
    fun hKR => hNK ((full_equivalence hB).2.1.mp hKR)
  have hR1 : KashaVavilov.RateData (extendRad Kasha.Examples.antiKashaSystem)
      (extendIc Kasha.Examples.antiKashaSystem) 1 :=
    KashaVavilov.rateDataMono hB.rateData (by omega)
  have hU1 : KashaVavilov.upperYield (extendRad Kasha.Examples.antiKashaSystem)
      (extendIc Kasha.Examples.antiKashaSystem) 1 = 1 / 2 := by
    rw [KashaVavilov.upperYield_succ hR1, KashaVavilov.upperYield_zero, mul_zero, add_zero]
    unfold KashaVavilov.radBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.antiKashaSystem
    norm_num
  have hU2 : KashaVavilov.upperYield (extendRad Kasha.Examples.antiKashaSystem)
      (extendIc Kasha.Examples.antiKashaSystem) 2 = 1 / 2 := by
    rw [KashaVavilov.upperYield_succ hB.rateData, hU1]
    have hR2 : KashaVavilov.radBranch (extendRad Kasha.Examples.antiKashaSystem)
        (extendIc Kasha.Examples.antiKashaSystem) 2 = 0 := by
      unfold KashaVavilov.radBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.antiKashaSystem
      norm_num
    have hI2 : KashaVavilov.icBranch (extendRad Kasha.Examples.antiKashaSystem)
        (extendIc Kasha.Examples.antiKashaSystem) 2 = 1 := by
      unfold KashaVavilov.icBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.antiKashaSystem
      norm_num
    rw [hR2, hI2]
    norm_num
  have hVat : KashaVavilov.VavilovAt (extendRad Kasha.Examples.antiKashaSystem)
      (extendIc Kasha.Examples.antiKashaSystem) 1 := by
    show KashaVavilov.fluoYield (extendRad Kasha.Examples.antiKashaSystem)
        (extendIc Kasha.Examples.antiKashaSystem) 2 =
      KashaVavilov.fluoYield (extendRad Kasha.Examples.antiKashaSystem)
        (extendIc Kasha.Examples.antiKashaSystem) 1
    rw [KashaVavilov.fluoYield_succ hB.rateData]
    have hR2 : KashaVavilov.radBranch (extendRad Kasha.Examples.antiKashaSystem)
        (extendIc Kasha.Examples.antiKashaSystem) 2 = 0 := by
      unfold KashaVavilov.radBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.antiKashaSystem
      norm_num
    have hI2 : KashaVavilov.icBranch (extendRad Kasha.Examples.antiKashaSystem)
        (extendIc Kasha.Examples.antiKashaSystem) 2 = 1 := by
      unfold KashaVavilov.icBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.antiKashaSystem
      norm_num
    rw [hR2, hI2, zero_add, one_mul]
  exact ⟨hB, hNV, hNKR, hNK, Kasha.Examples.antiKashaSystem_upperYield, hU2, hVat⟩

/-- Witness 3 (Quantitative separation): On Right's `Kasha.Examples.uniformSystem 3`
(`N = 2`, `rad = ic = (1, 1, 1)`), `bridgePremise` holds, yet Left's cascade-weighted
`upperYield` is `3/4` while Right's intrinsic `upperYield` is `1` (`3/4 < 1`). -/
theorem uniformSystem3_strict_upperYield_gap :
    bridgePremise (extendRad (Kasha.Examples.uniformSystem 3)) (extendIc (Kasha.Examples.uniformSystem 3)) 2
      (Kasha.Examples.uniformSystem 3) ∧
    KashaVavilov.upperYield (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 2 = 3 / 4 ∧
    (Kasha.Examples.uniformSystem 3).upperYield 0 = 1 ∧
    KashaVavilov.upperYield (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 2 <
      (Kasha.Examples.uniformSystem 3).upperYield 0 := by
  have hB : bridgePremise (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 2 (Kasha.Examples.uniformSystem 3) := by
    refine ⟨extendRateData _, extend_aligned _, ?_, ?_⟩
    · unfold LowestLevelEmits extendRad Kasha.Examples.uniformSystem; norm_num
    · unfold LowestLevelLossy extendIc Kasha.Examples.uniformSystem; norm_num
  have hR1 : KashaVavilov.RateData (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 1 :=
    KashaVavilov.rateDataMono hB.rateData (by omega)
  have hU1 : KashaVavilov.upperYield (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 1 = 1 / 2 := by
    rw [KashaVavilov.upperYield_succ hR1, KashaVavilov.upperYield_zero, mul_zero, add_zero]
    unfold KashaVavilov.radBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.uniformSystem
    norm_num
  have hU2 : KashaVavilov.upperYield (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 2 = 3 / 4 := by
    rw [KashaVavilov.upperYield_succ hB.rateData, hU1]
    have hR2 : KashaVavilov.radBranch (extendRad (Kasha.Examples.uniformSystem 3))
        (extendIc (Kasha.Examples.uniformSystem 3)) 2 = 1 / 2 := by
      unfold KashaVavilov.radBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.uniformSystem
      norm_num
    have hI2 : KashaVavilov.icBranch (extendRad (Kasha.Examples.uniformSystem 3))
        (extendIc (Kasha.Examples.uniformSystem 3)) 2 = 1 / 2 := by
      unfold KashaVavilov.icBranch KashaVavilov.decay extendRad extendIc Kasha.Examples.uniformSystem
      norm_num
    rw [hR2, hI2]
    norm_num
  have hRightU : (Kasha.Examples.uniformSystem 3).upperYield 0 = 1 := by
    rw [Kasha.Examples.uniformSystem_upperYield 3 0]
    have hcard : (Kasha.upperLevels (0 : Fin 3)).card = 2 := by decide
    rw [hcard]
    norm_num
  refine ⟨hB, hU2, hRightU, ?_⟩
  rw [hU2, hRightU]
  norm_num

/-- Boundary B2 (Necessity of BP3 `0 < ic 0`): At the lossless boundary `ic 0 = 0`,
`KashaBridge` holds (`RateData`, BP1, BP2 `0 < rad 0`), Left's `VavilovUpTo` holds,
yet Right's `KashaBehavior 0` and `L.upperYield 0 = 0` both FAIL (`L.upperYield 0 = 1/2`). -/
theorem lossless_boundary_separates_vavilov_and_kasha :
    ∃ (L : Kasha.LevelSystem 2),
      KashaBridge losslessRad losslessIc 1 L ∧
      losslessIc 0 = 0 ∧
      KashaVavilov.VavilovUpTo losslessRad losslessIc 1 ∧
      ¬ L.KashaBehavior 0 ∧
      L.upperYield 0 = 1 / 2 := by
  have hR : KashaVavilov.RateData losslessRad losslessIc 1 := by
    refine ⟨fun n hn => ?_, fun _ => by unfold losslessRad; norm_num, fun n => ?_⟩
    · interval_cases n <;> unfold KashaVavilov.decay losslessRad losslessIc <;> norm_num
    · unfold losslessIc
      split_ifs <;> norm_num
  let L : Kasha.LevelSystem 2 := toLevelSystem hR
  have hKB : KashaBridge losslessRad losslessIc 1 L :=
    ⟨hR, toLevelSystem_aligned hR, by unfold LowestLevelEmits losslessRad; norm_num⟩
  have hV : KashaVavilov.VavilovUpTo losslessRad losslessIc 1 := by
    intro i hi
    interval_cases i
    show KashaVavilov.fluoYield losslessRad losslessIc 1 =
      KashaVavilov.fluoYield losslessRad losslessIc 0
    have hf0 : KashaVavilov.fluoYield losslessRad losslessIc 0 = 1 := by
      rw [KashaVavilov.fluoYield_zero]
      unfold KashaVavilov.radBranch KashaVavilov.decay losslessRad losslessIc
      norm_num
    have hf1 : KashaVavilov.fluoYield losslessRad losslessIc 1 = 1 := by
      rw [KashaVavilov.fluoYield_succ hR, hf0]
      have hR1 : KashaVavilov.radBranch losslessRad losslessIc 1 = 1 / 2 := by
        unfold KashaVavilov.radBranch KashaVavilov.decay losslessRad losslessIc; norm_num
      have hI1 : KashaVavilov.icBranch losslessRad losslessIc 1 = 1 / 2 := by
        unfold KashaVavilov.icBranch KashaVavilov.decay losslessRad losslessIc; norm_num
      rw [hR1, hI1]; norm_num
    rw [hf0, hf1]
  have hU : L.upperYield 0 = 1 / 2 := by
    rw [right_upperYield_zero_eq_sum_radBranch (toLevelSystem_aligned hR)]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    unfold KashaVavilov.radBranch KashaVavilov.decay losslessRad losslessIc
    norm_num
  have hNK : ¬ L.KashaBehavior 0 := by
    intro hK
    have hs : L.IsLowestEmitting 0 :=
      isLowestEmitting_zero_of_lowestLevelEmits hKB.aligned hKB.lowest_emits
    have h0 := (Kasha.LevelSystem.kashaBehavior_iff_upperYield_eq_zero L 0 hs).mp hK
    rw [hU] at h0
    norm_num at h0
  exact ⟨L, hKB, by unfold losslessIc; norm_num, hV, hNK, hU⟩

/-- Boundary B3 (Necessity of BP2 `0 < rad 0`): Right's `Kasha.Examples.shiftedSystem`
(`N = 2`, `rad = (0, 1, 0)`, `ic = (1, 1, 1)`) has `RateData`, BP1, and BP3 (`0 < ic 0`),
and satisfies Right's `IsLowestEmitting 1`, `KashaBehavior 1`, and `upperYield 1 = 0`,
yet FAILS both Left's `KashaRule` and Left's `VavilovUpTo`. -/
theorem shiftedSystem_separates_right_from_left :
    KashaVavilov.RateData (extendRad Kasha.Examples.shiftedSystem)
      (extendIc Kasha.Examples.shiftedSystem) 2 ∧
    RateTableAlignment (extendRad Kasha.Examples.shiftedSystem)
      (extendIc Kasha.Examples.shiftedSystem) 2 Kasha.Examples.shiftedSystem ∧
    LowestLevelLossy (extendIc Kasha.Examples.shiftedSystem) ∧
    Kasha.Examples.shiftedSystem.IsLowestEmitting 1 ∧
    Kasha.Examples.shiftedSystem.KashaBehavior 1 ∧
    Kasha.Examples.shiftedSystem.upperYield 1 = 0 ∧
    ¬ KashaVavilov.KashaRule (extendRad Kasha.Examples.shiftedSystem)
      (extendIc Kasha.Examples.shiftedSystem) 2 ∧
    ¬ KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.shiftedSystem)
      (extendIc Kasha.Examples.shiftedSystem) 2 := by
  have hR := extendRateData Kasha.Examples.shiftedSystem
  have hA := extend_aligned Kasha.Examples.shiftedSystem
  have hLoss : LowestLevelLossy (extendIc Kasha.Examples.shiftedSystem) := by
    unfold LowestLevelLossy extendIc Kasha.Examples.shiftedSystem; norm_num
  have hs := Kasha.Examples.shiftedSystem_isLowestEmitting
  have hU := Kasha.Examples.shiftedSystem_upperYield
  have hKB : Kasha.Examples.shiftedSystem.KashaBehavior 1 :=
    Kasha.LevelSystem.kashaBehavior_of_upperYield_eq_zero _ 1 hs hU
  have hNKR : ¬ KashaVavilov.KashaRule (extendRad Kasha.Examples.shiftedSystem)
      (extendIc Kasha.Examples.shiftedSystem) 2 := by
    intro hKR
    have h10 := ((kashaRule_iff_zero_and_kashaBehavior hR hA 1 hs).mp hKR).1
    exact absurd h10 (by decide)
  have hNV : ¬ KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.shiftedSystem)
      (extendIc Kasha.Examples.shiftedSystem) 2 := by
    intro hV
    have h10 := ((vavilovUpTo_iff_zero_and_kashaBehavior hR hA hLoss 1 hs).mp hV).1
    exact absurd h10 (by decide)
  exact ⟨hR, hA, hLoss, hs, hKB, hU, hNKR, hNV⟩

/-- Boundary B4 (Completely dark ladder `rad ≡ 0`, `ic ≡ 1`): Left's `KashaRule`
and `VavilovUpTo` hold vacuously (with `0 < ic 0`), yet Right has NO lowest
emitting level (`¬ ∃ s, L.IsLowestEmitting s`). -/
theorem all_dark_ladder_has_no_lowest_emitting :
    ∃ (L : Kasha.LevelSystem 3),
      KashaVavilov.RateData darkRad unitIc 2 ∧
      RateTableAlignment darkRad unitIc 2 L ∧
      LowestLevelLossy unitIc ∧
      KashaVavilov.KashaRule darkRad unitIc 2 ∧
      KashaVavilov.VavilovUpTo darkRad unitIc 2 ∧
      ¬ ∃ s : Fin 3, L.IsLowestEmitting s := by
  have hR : KashaVavilov.RateData darkRad unitIc 2 := by
    refine ⟨fun _ _ => by unfold KashaVavilov.decay darkRad unitIc; norm_num,
      fun _ => by unfold darkRad; norm_num,
      fun _ => by unfold unitIc; norm_num⟩
  let L : Kasha.LevelSystem 3 := toLevelSystem hR
  have hA := toLevelSystem_aligned hR
  have hLoss : LowestLevelLossy unitIc := by unfold LowestLevelLossy unitIc; norm_num
  have hKR : KashaVavilov.KashaRule darkRad unitIc 2 :=
    KashaVavilov.kashaRule_of_rad_zero hR (fun _ _ _ => rfl)
  have hV : KashaVavilov.VavilovUpTo darkRad unitIc 2 :=
    (KashaVavilov.kashaVavilovAdjudication.2.2.1 darkRad unitIc 2 hR hLoss).mp hKR
  have hNo : ¬ ∃ s : Fin 3, L.IsLowestEmitting s := by
    rintro ⟨s, hs⟩
    exact hs.1 rfl
  exact ⟨L, hR, hA, hLoss, hKR, hV, hNo⟩

/-- Boundary B5 (One-step `VavilovAt` vs Right's `KashaBehavior 0` — forward failure):
On `kashaNotVavilovRad = (1, 0, 1)`, `unitIc = (1, 1, 1)`, `bridgePremise` holds at
`N = 1` and Right's `L₁.KashaBehavior 0` holds, yet Left's one-step `VavilovAt ... 1`
FAILS (`fluoYield 1 = 1/2 ≠ 3/4 = fluoYield 2`). -/
theorem kashaBehavior_not_implies_vavilovAt :
    ∃ (L₁ : Kasha.LevelSystem 2),
      KashaVavilov.RateData kashaNotVavilovRad unitIc 2 ∧
      bridgePremise kashaNotVavilovRad unitIc 1 L₁ ∧
      L₁.KashaBehavior 0 ∧
      ¬ KashaVavilov.VavilovAt kashaNotVavilovRad unitIc 1 := by
  have hR2 : KashaVavilov.RateData kashaNotVavilovRad unitIc 2 := by
    refine ⟨fun n hn => ?_, fun n => ?_, fun _ => by unfold unitIc; norm_num⟩
    · interval_cases n <;> unfold KashaVavilov.decay kashaNotVavilovRad unitIc <;> norm_num
    · unfold kashaNotVavilovRad; split_ifs <;> norm_num
  have hR1 : KashaVavilov.RateData kashaNotVavilovRad unitIc 1 :=
    KashaVavilov.rateDataMono hR2 (by omega)
  let L₁ : Kasha.LevelSystem 2 := toLevelSystem hR1
  have hB1 : bridgePremise kashaNotVavilovRad unitIc 1 L₁ :=
    ⟨hR1, toLevelSystem_aligned hR1,
      by unfold LowestLevelEmits kashaNotVavilovRad; norm_num,
      by unfold LowestLevelLossy unitIc; norm_num⟩
  have hKR1 : KashaVavilov.KashaRule kashaNotVavilovRad unitIc 1 :=
    KashaVavilov.kashaRule_of_rad_zero hR1 fun i hi1 hiN => by
      have hi : i = 1 := by omega
      subst hi
      unfold kashaNotVavilovRad; norm_num
  have hKB1 : L₁.KashaBehavior 0 := (full_equivalence hB1).2.1.mp hKR1
  have hNVat : ¬ KashaVavilov.VavilovAt kashaNotVavilovRad unitIc 1 := by
    intro hVat
    have hf0 : KashaVavilov.fluoYield kashaNotVavilovRad unitIc 0 = 1 / 2 := by
      rw [KashaVavilov.fluoYield_zero]
      unfold KashaVavilov.radBranch KashaVavilov.decay kashaNotVavilovRad unitIc; norm_num
    have hf1 : KashaVavilov.fluoYield kashaNotVavilovRad unitIc 1 = 1 / 2 := by
      rw [KashaVavilov.fluoYield_succ hR1, hf0]
      have hr : KashaVavilov.radBranch kashaNotVavilovRad unitIc 1 = 0 := by
        unfold KashaVavilov.radBranch KashaVavilov.decay kashaNotVavilovRad unitIc; norm_num
      have hi : KashaVavilov.icBranch kashaNotVavilovRad unitIc 1 = 1 := by
        unfold KashaVavilov.icBranch KashaVavilov.decay kashaNotVavilovRad unitIc; norm_num
      rw [hr, hi]; norm_num
    have hf2 : KashaVavilov.fluoYield kashaNotVavilovRad unitIc 2 = 3 / 4 := by
      rw [KashaVavilov.fluoYield_succ hR2, hf1]
      have hr : KashaVavilov.radBranch kashaNotVavilovRad unitIc 2 = 1 / 2 := by
        unfold KashaVavilov.radBranch KashaVavilov.decay kashaNotVavilovRad unitIc; norm_num
      have hi : KashaVavilov.icBranch kashaNotVavilovRad unitIc 2 = 1 / 2 := by
        unfold KashaVavilov.icBranch KashaVavilov.decay kashaNotVavilovRad unitIc; norm_num
      rw [hr, hi]; norm_num
    have hEq : KashaVavilov.fluoYield kashaNotVavilovRad unitIc 2 =
        KashaVavilov.fluoYield kashaNotVavilovRad unitIc 1 := hVat
    rw [hf1, hf2] at hEq
    norm_num at hEq
  exact ⟨L₁, hR2, hB1, hKB1, hNVat⟩

end ChemRelation
