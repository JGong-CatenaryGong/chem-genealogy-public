/-
  ChemRelation — bridge algebra for TH-000002 (Conical Intersection) versus
  TH-000032 (Kasha Rule).

  This module discharges the algebraic steps used by the main comparison
  theorems in `Statements.lean`:

  * `ci_gap_zero_iff_square_sum` — the CI gap vanishes iff the sum of the two
    nonnegative squares $(a-d)^2$ and $4b^2$ vanishes;
  * `GapRateBridge.upperYield_zero_iff_gap_zero` — on the explicit bridge the
    Kasha upper-level emission yield vanishes iff the encoded CI gap vanishes;
  * `GapRateBridge.upperYield_zero_iff_degenerate` — combining the two accepted
    criteria gives the bridge-conditional zero-characterization equivalence;
  * `GapRateBridge.upperYield_eq_gap_div` — the encoded yield is
    $\mathrm{gap}/(\mathrm{gap}+1)$, a concrete closed form on the bridge.

  All statements are conditional on the explicit bridge; none is a global
  assumption.  Toolchain: leanprover/lean4:v4.36.0, kernel-1.0.0.
-/
import Definitions
import Mathlib.Tactic.FinCases

namespace ChemRelation

/-- CI 能隙为零等价于两个非负平方项之和为零（中文）：由已接受的
`CI.gap_eq_sqrt` 与 `Real.sqrt_eq_zero` 得到。该形式把 CI 判据暴露为“非负分量之和
为零”的零刻画。

The CI gap vanishes iff the sum of the two nonnegative squares vanishes, obtained
from the accepted `CI.gap_eq_sqrt` and `Real.sqrt_eq_zero`.  This exhibits the CI
criterion as a zero-characterization of a sum of nonnegative components. -/
theorem ci_gap_zero_iff_square_sum (a b d : ℝ) :
    CI.gap a b d = 0 ↔ (a - d) ^ 2 + 4 * b ^ 2 = 0 := by
  rw [CI.gap_eq_sqrt]
  exact Real.sqrt_eq_zero (by positivity)

/-- 两个非负实数之和为零当且仅当二者都为零（中文）：这是 CI 平方和判据与 Kasha
非负发射贡献和判据共用的代数机制。

The sum of two nonnegative reals vanishes iff both vanish: the algebraic
mechanism shared by the CI sum-of-squares criterion and the Kasha
nonnegative-contribution criterion. -/
theorem nonneg_pair_zero_iff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y = 0 ↔ x = 0 ∧ y = 0 :=
  add_eq_zero_iff_of_nonneg hx hy

/-- 有限个非负项之和为零当且仅当每一项都为零（中文）：Kasha 判据所用的
`Finset.sum_eq_zero_iff_of_nonneg`，此处作为共享的零刻画原则显式记录。

A finite sum of nonnegative terms vanishes iff every term does: the
`Finset.sum_eq_zero_iff_of_nonneg` principle used by the Kasha criterion, recorded
explicitly as the shared zero-characterization principle. -/
theorem nonneg_finset_sum_zero_iff {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, f i) = 0 ↔ ∀ i ∈ I, f i = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg hf

namespace GapRateBridge

variable {a b d : ℝ} (B : GapRateBridge a b d)

/-- 桥下 Kasha 高能级发射产额为零当且仅当编码的 CI 能隙为零（中文）：直接组合
已接受的 `Kasha.LevelSystem.upperYield_eq_zero_iff` 与桥字段 `rad_one`。

Under the bridge, the Kasha upper-level emission yield vanishes iff the encoded
CI gap vanishes: a direct combination of the accepted
`Kasha.LevelSystem.upperYield_eq_zero_iff` and the bridge field `rad_one`. -/
theorem upperYield_zero_iff_gap_zero :
    B.L.upperYield 0 = 0 ↔ CI.gap a b d = 0 := by
  rw [Kasha.LevelSystem.upperYield_eq_zero_iff B.L 0 B.isLowestEmitting]
  constructor
  · intro h
    have h1 : B.L.rad 1 = 0 := h 1 (by decide)
    rwa [B.rad_one] at h1
  · intro hg n hn
    have hn1 : n = 1 := by
      fin_cases n
      · simp at hn
      · rfl
    rw [hn1, B.rad_one, hg]

/-- 桥下 Kasha 高能级发射产额为零当且仅当 CI 二态模型简并（中文）：把
`upperYield_zero_iff_gap_zero` 与已接受的 `CI.gap_eq_zero_iff` 复合。

Under the bridge, the Kasha upper-level emission yield vanishes iff the CI
two-state model is degenerate: compose `upperYield_zero_iff_gap_zero` with the
accepted `CI.gap_eq_zero_iff`. -/
theorem upperYield_zero_iff_degenerate :
    B.L.upperYield 0 = 0 ↔ a = d ∧ b = 0 :=
  (B.upperYield_zero_iff_gap_zero).trans (CI.gap_eq_zero_iff a b d)

/-- 桥下高能级发射产额就是能级 `1` 的发射贡献（中文）：因为 `0` 之上只有能级 `1`。

Under the bridge the upper-level yield is exactly the emission contribution of
level `1`, because `1` is the only level above `0`. -/
theorem upperYield_eq_emissionContribution_one :
    B.L.upperYield 0 = B.L.emissionContribution 1 := by
  have h : Kasha.upperLevels (0 : Fin 2) = {1} := by decide
  rw [Kasha.LevelSystem.upperYield, h, Finset.sum_singleton]

/-- 桥下高能级发射产额的闭式（中文）：$\mathrm{gap}/(\mathrm{gap}+1)$。

Closed form of the encoded upper-level yield: $\mathrm{gap}/(\mathrm{gap}+1)$. -/
theorem upperYield_eq_gap_div :
    B.L.upperYield 0 = CI.gap a b d / (CI.gap a b d + 1) := by
  rw [B.upperYield_eq_emissionContribution_one]
  unfold Kasha.LevelSystem.emissionContribution Kasha.LevelSystem.totalDecay
  rw [B.rad_one, B.ic_one]

end GapRateBridge

end ChemRelation
