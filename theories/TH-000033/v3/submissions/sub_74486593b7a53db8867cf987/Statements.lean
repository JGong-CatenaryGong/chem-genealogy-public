/-
  ChemRelation — Statements.lean
  Primary relation statement, unpacked and weakened forms, compatibility-boundary
  exclusion lemmas, and concrete non-empty witnesses for the formal relation
  between:
    Left  : TH-000033 v3 — Kasha-Vavilov Rule (`KashaVavilov`, sub_898aeef261bd6266d3eab5ae)
    Right : TH-000032 v3 — Kasha Rule (`Kasha`, sub_2ea1981f55bf59d5148861d8)

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

noncomputable section

namespace ChemRelation

/-! ### Primary declaration / 主关系声明 -/

/-- Primary theorem (`ChemRelation.Result`):
Under the explicit bridge premise bundle `bridgePremise rad ic N L`
(Left's `RateData rad ic N`, BP1 `RateTableAlignment`, BP2 `LowestLevelEmits`
`0 < rad 0`, and BP3 `LowestLevelLossy` `0 < ic 0`), Left's closed Vavilov rule,
Left's cascade Kasha rule, Right's Kasha behavior at level `0`, and the vanishing
of Right's unweighted intrinsic upper yield at level `0` are mutually equivalent,
while Left's cascade-weighted upper yield never exceeds Right's unweighted
intrinsic upper yield. -/
theorem Result {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hB : bridgePremise rad ic N L) :
    (KashaVavilov.VavilovUpTo rad ic N ↔ KashaVavilov.KashaRule rad ic N) ∧
    (KashaVavilov.KashaRule rad ic N ↔ L.KashaBehavior 0) ∧
    (L.KashaBehavior 0 ↔ L.upperYield 0 = 0) ∧
    KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 :=
  full_equivalence hB

/-- Unpacked form of `ChemRelation.Result`: every bridge premise is passed as an
explicit standalone hypothesis (demonstrating that no assumption is hidden inside
the `bridgePremise` structure). -/
theorem Result_unpacked (rad ic : ℕ → ℝ) (N : ℕ) (L : Kasha.LevelSystem (N + 1))
    (hR : KashaVavilov.RateData rad ic N)
    (hA : RateTableAlignment rad ic N L)
    (hE : LowestLevelEmits rad)
    (hL : LowestLevelLossy ic) :
    (KashaVavilov.VavilovUpTo rad ic N ↔ KashaVavilov.KashaRule rad ic N) ∧
    (KashaVavilov.KashaRule rad ic N ↔ L.KashaBehavior 0) ∧
    (L.KashaBehavior 0 ↔ L.upperYield 0 = 0) ∧
    KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 :=
  Result ⟨hR, hA, hE, hL⟩

/-- Kasha-only equivalence (BP1 + BP2, without BP3 `0 < ic 0`): even at the
lossless boundary `ic 0 = 0`, Left's cascade `KashaRule` remains equivalent to
Right's `KashaBehavior 0` and `L.upperYield 0 = 0`, and Right's `KashaBehavior 0`
still implies Left's `VavilovUpTo`. -/
theorem Result_kasha_only {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hKB : KashaBridge rad ic N L) :
    (KashaVavilov.KashaRule rad ic N ↔ L.KashaBehavior 0) ∧
    (L.KashaBehavior 0 ↔ L.upperYield 0 = 0) ∧
    (L.KashaBehavior 0 → KashaVavilov.VavilovUpTo rad ic N) ∧
    KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 := by
  have hs := isLowestEmitting_zero_of_lowestLevelEmits hKB.aligned hKB.lowest_emits
  exact ⟨kashaRule_iff_kashaBehavior_zero hKB,
    Kasha.LevelSystem.kashaBehavior_iff_upperYield_eq_zero L 0 hs,
    kashaBehavior_zero_implies_vavilovUpTo hKB,
    kv_upperYield_le_kasha_upperYield hKB.rateData hKB.aligned⟩

/-- Zero-set equivalence & universal quantitative bounds (BP1 alone, without
`0 < rad 0` or `0 < ic 0`): Left's cascade `KashaRule` and Right's `L.upperYield 0 = 0`
have identical zero sets, and Left's cascade upper yield is bounded above by both
Right's unweighted upper yield and `1`. -/
theorem Result_zero_set_only {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hR : KashaVavilov.RateData rad ic N) (hA : RateTableAlignment rad ic N L) :
    (KashaVavilov.KashaRule rad ic N ↔ L.upperYield 0 = 0) ∧
    KashaVavilov.upperYield rad ic N ≤ L.upperYield 0 ∧
    KashaVavilov.upperYield rad ic N ≤ 1 :=
  ⟨kashaRule_iff_right_upperYield_eq_zero hR hA,
    kv_upperYield_le_kasha_upperYield hR hA,
    kv_upperYield_le_one hR⟩

/-- Arbitrary lowest emitting level `s : Fin (N + 1)`: Left's `KashaRule` (and,
with `0 < ic 0`, Left's `VavilovUpTo`) holds iff BOTH `s = 0` and Right's
`L.KashaBehavior s` hold. -/
theorem Result_general_lowest_emitting {rad ic : ℕ → ℝ} {N : ℕ}
    {L : Kasha.LevelSystem (N + 1)} (hR : KashaVavilov.RateData rad ic N)
    (hA : RateTableAlignment rad ic N L) (hLoss : LowestLevelLossy ic)
    (s : Fin (N + 1)) (hs : L.IsLowestEmitting s) :
    (KashaVavilov.KashaRule rad ic N ↔ (s = 0 ∧ L.KashaBehavior s)) ∧
    (KashaVavilov.VavilovUpTo rad ic N ↔ (s = 0 ∧ L.KashaBehavior s)) :=
  ⟨kashaRule_iff_zero_and_kashaBehavior hR hA s hs,
    vavilovUpTo_iff_zero_and_kashaBehavior hR hA hLoss s hs⟩

/-- Small-ladder quantitative coincidence: for `N = 0` (1 level) and `N = 1`
(2 levels), cascade screening is trivial (`cascade = 1`) so the two `upperYield`
real values agree identically. -/
theorem small_ladder_exact_yield_agreement :
    (∀ (rad ic : ℕ → ℝ) (L : Kasha.LevelSystem 1),
      RateTableAlignment rad ic 0 L → KashaVavilov.upperYield rad ic 0 = L.upperYield 0) ∧
    (∀ (rad ic : ℕ → ℝ) (L : Kasha.LevelSystem 2),
      RateTableAlignment rad ic 1 L → KashaVavilov.upperYield rad ic 1 = L.upperYield 0) :=
  ⟨fun _ _ _ hA => kv_upperYield_eq_kasha_upperYield_at_zero hA,
    fun _ _ _ hA => kv_upperYield_eq_kasha_upperYield_at_one hA⟩

/-! ### Non-empty concrete witnesses / 非空具体见证 -/

/-- Non-emptiness of `bridgePremise` (prevents vacuous truth): witnessed by
Right's `Kasha.Examples.kashaSystem` at `N = 2`. -/
theorem witness_bridgePremise_nonempty :
    ∃ (rad ic : ℕ → ℝ) (L : Kasha.LevelSystem 3), bridgePremise rad ic 2 L :=
  ⟨extendRad Kasha.Examples.kashaSystem, extendIc Kasha.Examples.kashaSystem,
    Kasha.Examples.kashaSystem, kashaSystem_bridgePremise⟩

/-- Concrete Kasha-compliant witness (`Kasha.Examples.kashaSystem`): satisfies
`bridgePremise` and realizes the true branch of all four equivalent predicates
with constant total fluorescence yield `1/2`. -/
theorem witness_kasha_compliant :
    bridgePremise (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2
      Kasha.Examples.kashaSystem ∧
    KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2 ∧
    KashaVavilov.KashaRule (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2 ∧
    Kasha.Examples.kashaSystem.KashaBehavior 0 ∧
    Kasha.Examples.kashaSystem.upperYield 0 = 0 ∧
    KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 0 = 1 / 2 ∧
    KashaVavilov.fluoYield (extendRad Kasha.Examples.kashaSystem) (extendIc Kasha.Examples.kashaSystem) 2 = 1 / 2 :=
  kashaSystem_all_hold

/-- Concrete anti-Kasha witness (`Kasha.Examples.antiKashaSystem`): satisfies
`bridgePremise`, realizes the false branch of all four equivalent predicates
(`upperYield = 1/2`), and simultaneously witnesses one-step `VavilovAt ... 1`
without `KashaBehavior 0` (linking Right's `antiKashaSystem` to Left's row 2). -/
theorem witness_anti_kasha_and_vavilovAt :
    bridgePremise (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2
      Kasha.Examples.antiKashaSystem ∧
    ¬ KashaVavilov.VavilovUpTo (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2 ∧
    ¬ KashaVavilov.KashaRule (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2 ∧
    ¬ Kasha.Examples.antiKashaSystem.KashaBehavior 0 ∧
    Kasha.Examples.antiKashaSystem.upperYield 0 = 1 / 2 ∧
    KashaVavilov.upperYield (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 2 = 1 / 2 ∧
    KashaVavilov.VavilovAt (extendRad Kasha.Examples.antiKashaSystem) (extendIc Kasha.Examples.antiKashaSystem) 1 :=
  antiKashaSystem_all_fail_and_vavilovAt_holds

/-- Quantitative non-identity witness (`Kasha.Examples.uniformSystem 3`): inside
`bridgePremise`, Left's cascade upper yield (`3/4`) is strictly less than Right's
intrinsic upper yield (`1`), proving the two `upperYield` observables are distinct
outside the zero-leak Kasha regime. -/
theorem witness_quantitative_strict_gap :
    bridgePremise (extendRad (Kasha.Examples.uniformSystem 3)) (extendIc (Kasha.Examples.uniformSystem 3)) 2
      (Kasha.Examples.uniformSystem 3) ∧
    KashaVavilov.upperYield (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 2 = 3 / 4 ∧
    (Kasha.Examples.uniformSystem 3).upperYield 0 = 1 ∧
    KashaVavilov.upperYield (extendRad (Kasha.Examples.uniformSystem 3))
      (extendIc (Kasha.Examples.uniformSystem 3)) 2 <
      (Kasha.Examples.uniformSystem 3).upperYield 0 :=
  uniformSystem3_strict_upperYield_gap

/-! ### Compatibility-boundary & exclusion-point lemmas / 兼容性边界与排除点引理 -/

/-- Exclusion point 1 (Dropping BP3 `0 < ic 0`): at the lossless boundary `ic 0 = 0`,
Left's `VavilovUpTo` holds while Right's `KashaBehavior 0` fails (`upperYield = 1/2`). -/
theorem exclusion_lossless_boundary :
    ∃ (L : Kasha.LevelSystem 2),
      KashaBridge losslessRad losslessIc 1 L ∧
      losslessIc 0 = 0 ∧
      KashaVavilov.VavilovUpTo losslessRad losslessIc 1 ∧
      ¬ L.KashaBehavior 0 ∧
      L.upperYield 0 = 1 / 2 :=
  lossless_boundary_separates_vavilov_and_kasha

/-- Exclusion point 2 (Dropping BP2 `0 < rad 0`, shifted emitting level):
Right's `Kasha.Examples.shiftedSystem` satisfies `IsLowestEmitting 1` and
`KashaBehavior 1` with `0 < ic 0`, yet fails both Left's `KashaRule` and
Left's `VavilovUpTo`. -/
theorem exclusion_dark_lowest_state :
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
      (extendIc Kasha.Examples.shiftedSystem) 2 :=
  shiftedSystem_separates_right_from_left

/-- Exclusion point 3 (Dropping BP2 `0 < rad 0`, completely dark ladder):
Left's `KashaRule` and `VavilovUpTo` hold vacuously with `0 < ic 0`, while Right
has no lowest emitting level. -/
theorem exclusion_all_dark_no_lowest_emitting :
    ∃ (L : Kasha.LevelSystem 3),
      KashaVavilov.RateData darkRad unitIc 2 ∧
      RateTableAlignment darkRad unitIc 2 L ∧
      LowestLevelLossy unitIc ∧
      KashaVavilov.KashaRule darkRad unitIc 2 ∧
      KashaVavilov.VavilovUpTo darkRad unitIc 2 ∧
      ¬ ∃ s : Fin 3, L.IsLowestEmitting s :=
  all_dark_ladder_has_no_lowest_emitting

/-- Exclusion point 4 (Replacing closed `VavilovUpTo` by one-step `VavilovAt`):
Right's `KashaBehavior 0` on `Fin 2` (with `0 < rad 0` and `0 < ic 0`) does not
imply Left's one-step `VavilovAt rad ic 1`. -/
theorem exclusion_kashaBehavior_not_implies_vavilovAt :
    ∃ (L₁ : Kasha.LevelSystem 2),
      KashaVavilov.RateData kashaNotVavilovRad unitIc 2 ∧
      bridgePremise kashaNotVavilovRad unitIc 1 L₁ ∧
      L₁.KashaBehavior 0 ∧
      ¬ KashaVavilov.VavilovAt kashaNotVavilovRad unitIc 1 :=
  kashaBehavior_not_implies_vavilovAt

end ChemRelation
