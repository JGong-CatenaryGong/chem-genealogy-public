/-
  ChemRelation — Statements for the relation probe between TH-000002 (CI) and
  TH-000033 (Kasha–Vavilov Rule).

  `ChemRelation.ResultStatement` bundles the substantive content of the probe:
  * nonempty concrete witnesses on both sides (no vacuous implication);
  * the CI zero-locus characterization and the unboundedness of the CI gap;
  * the range bounds of the Kasha–Vavilov yields under `RateData`;
  * the formal mixing-factor identity and its one-way zero-locus consequence;
  * the two proved no-go theorems excluding any scale-proportional
    identification of the CI gap with the Kasha upper-level or total
    fluorescence yield, for arbitrary bridge functions satisfying `RateData`.

  `ChemRelation.Result` is the primary declaration of the artifact.  Its
  verdict is recorded in `report.json` as a `mathematicalCoincidence`: the
  mixing-factor identity is strictly proved, but it is a formal rate–energy
  identification only, not a chemical relation between the two cards.  The
  natural `resultEquivalence` reading is refuted by the range obstruction.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

noncomputable section

namespace ChemRelation

/-- The bundled result of this relation probe.

Every field refers to a concrete declaration of the two accepted interfaces
(`CI.*` / `KashaVavilov.*`) or to an explicit bridge predicate from
`Definitions.lean`; the structure is not an isolated `True`. -/
structure ResultStatement : Prop where
  /-- Left endpoint is inhabited and degenerate at the origin. -/
  left_degenerate_point : CI.gap 0 0 0 = 0
  /-- Left endpoint is inhabited with a nonzero gap. -/
  left_nonzero_point : CI.gap 0 1 0 = 2
  /-- The CI degeneracy criterion of TH-000002. -/
  left_zero_characterization :
    ∀ a b d : ℝ, CI.gap a b d = 0 ↔ a = d ∧ b = 0
  /-- The CI gap is unbounded above. -/
  left_unbounded : ∀ M : ℝ, ∃ a b d : ℝ, M < CI.gap a b d
  /-- The Kasha–Vavilov upper-level yield vanishes at level `0`. -/
  right_zero_yield :
    ∀ rad ic : ℕ → ℝ, KashaVavilov.upperYield rad ic 0 = 0
  /-- Under `RateData`, the upper-level yield lies in `[0,1]`. -/
  right_upper_bounded :
    ∀ (rad ic : ℕ → ℝ) (N : ℕ), KashaVavilov.RateData rad ic N →
      0 ≤ KashaVavilov.upperYield rad ic N ∧
        KashaVavilov.upperYield rad ic N ≤ 1
  /-- Under `RateData`, the total fluorescence yield lies in `[0,1]`. -/
  right_fluo_bounded :
    ∀ (rad ic : ℕ → ℝ) (N : ℕ), KashaVavilov.RateData rad ic N →
      0 ≤ KashaVavilov.fluoYield rad ic N ∧
        KashaVavilov.fluoYield rad ic N ≤ 1
  /-- A concrete admissible rate table satisfying the exact Kasha rule at
  `N = 1`. -/
  right_kasha_witness :
    ∃ rad ic : ℕ → ℝ,
      KashaVavilov.RateData rad ic 1 ∧ KashaVavilov.KashaRule rad ic 1
  /-- A concrete admissible rate table attaining `upperYield = 1` at `N = 1`,
  showing the range bound is sharp. -/
  right_bound_attained :
    ∃ rad ic : ℕ → ℝ,
      KashaVavilov.RateData rad ic 1 ∧
        KashaVavilov.upperYield rad ic 1 = 1
  /-- The formal mixing bridge is admissible away from the CI degeneracy:
  the rate table satisfies `KashaVavilov.RateData` at `N = 1`. -/
  mixing_admissible :
    ∀ (κ a b d : ℝ), 0 < κ → CI.gap a b d ≠ 0 →
      KashaVavilov.RateData (mixingRad κ a b d) (mixingIc κ a b d) 1
  /-- A concrete nondegenerate witness for the mixing-factor identity: at
  `(a,b,d) = (1,1,0)` the upper-level yield is `4/5`. -/
  mixing_witness :
    KashaVavilov.RateData (mixingRad 1 1 1 0) (mixingIc 1 1 1 0) 1 ∧
      mixingUpper 1 1 1 0 = 4 / 5
  /-- **Mixing-factor identity.**  Under the formal bridge
  $(\mathrm{rad}_1,\mathrm{ic}_1)=(\kappa\,4b^2,\kappa\,(a-d)^2)$, the Kasha
  upper-level yield at `N = 1` equals the CI mixing factor
  $4b^2/\mathrm{gap}^2$. -/
  mixing_factor_identity :
    ∀ (κ a b d : ℝ), κ ≠ 0 → CI.gap a b d ≠ 0 →
      mixingUpper κ a b d = 4 * b ^ 2 / CI.gap a b d ^ 2
  /-- **Zero-locus coincidence.**  The same upper-level yield vanishes exactly
  when the CI coupling vanishes. -/
  mixing_factor_zero_iff :
    ∀ (κ a b d : ℝ), κ ≠ 0 → (mixingUpper κ a b d = 0 ↔ b = 0)
  /-- **One-way consequence.**  CI degeneracy implies the Kasha rule at
  `N = 1` under the mixing-factor bridge. -/
  mixing_factor_implies_kasha :
    ∀ (κ : ℝ) (a b d : ℝ), κ ≠ 0 → CI.gap a b d = 0 →
      KashaVavilov.KashaRule (mixingRad κ a b d) (mixingIc κ a b d) 1
  /-- **Failure of the converse.**  The Kasha rule does not imply CI
  degeneracy. -/
  mixing_factor_not_converse :
    ∀ κ : ℝ, κ ≠ 0 →
      ∃ a b d : ℝ,
        KashaVavilov.KashaRule (mixingRad κ a b d) (mixingIc κ a b d) 1 ∧
          CI.gap a b d ≠ 0
  /-- **Exclusion theorem C3 (upper yield).**  No arbitrary bridge with
  `RateData` can make the CI gap a nonzero multiple of the Kasha upper-level
  yield at every CI triple. -/
  no_upper_yield_bridge :
    ∀ B : KashaBridge, ¬ KashaUpperPremise B
  /-- **Exclusion theorem C3 (fluorescence yield).**  Same for the total
  fluorescence yield. -/
  no_fluorescence_yield_bridge :
    ∀ B : KashaBridge, ¬ KashaFluoPremise B

/-- **Primary declaration.**  The bundled probe result for TH-000002 ×
TH-000033.  It records the nonempty witnesses, the CI and Kasha range
characterizations, the formal mixing-factor coincidence, and the two no-go
theorems for scale-proportional yield bridges. -/
theorem Result : ResultStatement where
  left_degenerate_point := left_degenerate_witness
  left_nonzero_point := left_nonzero_witness
  left_zero_characterization := CI.gap_eq_zero_iff
  left_unbounded := gap_unbounded
  right_zero_yield := KashaVavilov.upperYield_zero
  right_upper_bounded := fun _rad _ic _N h =>
    ⟨KashaVavilov.upperYield_nonneg h, upperYield_le_one h⟩
  right_fluo_bounded := fun _rad _ic _N h =>
    ⟨KashaVavilov.fluoYield_nonneg h, fluoYield_le_one h⟩
  right_kasha_witness :=
    ⟨kashaZeroRad, kashaZeroIc, kashaZero_rateData, kashaZero_rule⟩
  right_bound_attained :=
    ⟨kashaOneRad, kashaOneIc, kashaOne_rateData, kashaOne_upper⟩
  mixing_admissible := mixing_rateData
  mixing_witness := mixing_witness
  mixing_factor_identity := mixingUpper_eq_mixingFactor
  mixing_factor_zero_iff := mixingUpper_eq_zero_iff
  mixing_factor_implies_kasha := ci_degenerate_implies_kasha
  mixing_factor_not_converse := kasha_not_implies_ci_degenerate
  no_upper_yield_bridge := no_kasha_upper_bridge
  no_fluorescence_yield_bridge := no_kasha_fluo_bridge

/-- The CI degeneracy locus is a single point in the splitting plane: the gap
vanishes iff both splitting coordinates vanish.  This is the compatibility
boundary used in the report. -/
theorem left_zero_locus_is_point (x y : ℝ) :
    CI.splittingGap x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h2 : CI.splittingGap x y ^ 2 = 0 := by rw [h]; ring
    have hsq : CI.splittingGap x y ^ 2 = 4 * (x ^ 2 + y ^ 2) := by
      unfold CI.splittingGap
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [hsq] at h2
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩
  · rintro ⟨rfl, rfl⟩
    simp [CI.splittingGap]

/-- A concrete witness pair spanning both sides of the probe: the degenerate
CI point `(a,b,d) = (0,0,0)` and the admissible Kasha rate table with
`upperYield = 1` at `N = 1`. -/
theorem witness_pair :
    CI.gap 0 0 0 = 0 ∧
      KashaVavilov.upperYield kashaOneRad kashaOneIc 1 = 1 :=
  ⟨left_degenerate_witness, kashaOne_upper⟩

end ChemRelation
