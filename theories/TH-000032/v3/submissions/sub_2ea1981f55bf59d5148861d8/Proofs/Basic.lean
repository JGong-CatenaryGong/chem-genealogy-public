/-
  Theory TH-000032 — Kasha Rule (Kasha 规则)
  Basic proofs module / 基础证明模块.

  Theory Card (statement_en): For a level system with nonnegative radiative
  rates rad_n and internal-conversion rates ic_n, and positive total decay
  rad_n+ic_n for 1≤n≤N, define the upper-level emission yield as the sum of
  emission contributions from levels above the lowest emitting level. Kasha
  behavior holds if and only if every upper-level radiative rate is zero;
  equivalently upperYield=0.

  Theory Card (statement_zh): 对具有非负辐射率 rad_n 与内转换率 ic_n 的能级体系，
  若 1≤n≤N 时总衰变率 rad_n+ic_n 均为正，则把高能级发射产额定义为最低发射能级
  以上各能级发射贡献之和。Kasha 行为成立当且仅当所有高能级辐射率为零，等价地
  upperYield=0。

  This module contains the structure-free core of the Kasha criterion and the
  supporting lemmas on total decay rates, emission contributions, upper-level
  emission yields and the lowest emitting level. The card-level theorems and
  the concrete non-triviality witnesses are stated in `Statements`.

  Proof architecture / 证明结构:
  * `yieldsSum_eq_zero_iff` — the structure-free core: for bare rate tables
    with nonnegative entries, a sum of emission contributions vanishes iff
    every radiative rate in the summed index set vanishes. This is the
    unwrapped form of the card-level statements: every hypothesis is an
    explicit argument and no structure is involved;
  * `LevelSystem.emissionContribution_eq_zero_iff` — a level has vanishing
    emission contribution iff its radiative rate vanishes;
  * `LevelSystem.upperYield_eq_zero_iff_of_lt` — the criterion relative to an
    arbitrary reference level, obtained by instantiating the core lemma;
  * the lowest emitting level exists whenever some level emits, and is unique.

  No new physical premise is introduced here.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace Kasha

open scoped BigOperators

noncomputable section

/-! ### 高能级集合的隶属 / Membership in the upper levels -/

theorem mem_upperLevels {N : ℕ} {s n : Fin N} : n ∈ upperLevels s ↔ s < n :=
  Finset.mem_Ioi

/-! ### 解包核心 / Structure-free core -/

/-- 解包核心（中文）：对任意索引集 `I` 上的裸速率表 `rad`、`ic`，若各项非负，则发射
贡献之和 `∑_{n ∈ I} rad_n / (rad_n + ic_n)` 为零当且仅当 `I` 中每个辐射率为零。
正向用到"分母为零时分子必为零"（由非负性），反向是 `0 / x = 0`。所有假设都是显式
参数，不涉及任何结构。

Structure-free core: for bare rate tables `rad`, `ic` on an arbitrary index set
`I` with nonnegative entries, the sum of emission contributions
`∑_{n ∈ I} rad_n / (rad_n + ic_n)` vanishes iff every radiative rate in `I`
vanishes. The forward direction uses that a vanishing denominator forces a
vanishing numerator (by nonnegativity); the backward direction is `0 / x = 0`.
All hypotheses are explicit arguments and no structure is involved. -/
theorem yieldsSum_eq_zero_iff {ι : Type*} [DecidableEq ι] {rad ic : ι → ℝ} {I : Finset ι}
    (hrad : ∀ n ∈ I, 0 ≤ rad n) (hic : ∀ n ∈ I, 0 ≤ ic n) :
    (∑ n ∈ I, rad n / (rad n + ic n)) = 0 ↔ ∀ n ∈ I, rad n = 0 := by
  have hnn : ∀ n ∈ I, 0 ≤ rad n / (rad n + ic n) := fun n hn =>
    div_nonneg (hrad n hn) (add_nonneg (hrad n hn) (hic n hn))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h n hn
    rcases div_eq_zero_iff.mp (h n hn) with h0 | h0
    · exact h0
    · exact ((add_eq_zero_iff_of_nonneg (hrad n hn) (hic n hn)).mp h0).1
  · intro h n hn
    rw [h n hn, zero_div]

/-! ### 能级体系的基本性质 / Basic properties of a level system -/

namespace LevelSystem

theorem totalDecay_pos (L : LevelSystem N) (n : Fin N) : 0 < L.totalDecay n :=
  L.total_pos n

theorem totalDecay_nonneg (L : LevelSystem N) (n : Fin N) : 0 ≤ L.totalDecay n :=
  le_of_lt (L.total_pos n)

theorem emissionContribution_nonneg (L : LevelSystem N) (n : Fin N) :
    0 ≤ L.emissionContribution n :=
  div_nonneg (L.rad_nonneg n) (L.totalDecay_nonneg n)

/-- 发射贡献是介于 0 与 1 之间的真分数（用到卡片的正性假设）。
The emission contribution is a proper fraction between 0 and 1 (this is where
the card's positivity hypothesis enters). -/
theorem emissionContribution_le_one (L : LevelSystem N) (n : Fin N) :
    L.emissionContribution n ≤ 1 := by
  unfold emissionContribution
  exact (div_le_one (L.total_pos n)).2 (le_add_of_nonneg_right (L.ic_nonneg n))

/-- 发射贡献为零当且仅当辐射率为零。
The emission contribution vanishes iff the radiative rate vanishes. -/
theorem emissionContribution_eq_zero_iff (L : LevelSystem N) (n : Fin N) :
    L.emissionContribution n = 0 ↔ L.rad n = 0 := by
  unfold emissionContribution
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h0 | h0
    · exact h0
    · exact ((add_eq_zero_iff_of_nonneg (L.rad_nonneg n) (L.ic_nonneg n)).mp h0).1
  · intro h
    unfold totalDecay
    rw [h, zero_div]

theorem emissionContribution_pos_iff (L : LevelSystem N) (n : Fin N) :
    0 < L.emissionContribution n ↔ 0 < L.rad n := by
  constructor
  · intro h
    refine lt_of_le_of_ne (L.rad_nonneg n) (Ne.symm ?_)
    intro h0
    have h1 : L.emissionContribution n = 0 := (emissionContribution_eq_zero_iff L n).mpr h0
    exact lt_irrefl _ (h.trans_le (le_of_eq h1))
  · intro h
    exact div_pos h (L.total_pos n)

/-- `upperYield` 的展开形式：它正是解包核心所处理的和。
Expanded form of `upperYield`: it is exactly the sum handled by the
structure-free core. -/
theorem upperYield_eq_sum (L : LevelSystem N) (s : Fin N) :
    L.upperYield s = ∑ n ∈ upperLevels s, L.rad n / (L.rad n + L.ic n) :=
  rfl

theorem upperYield_nonneg (L : LevelSystem N) (s : Fin N) : 0 ≤ L.upperYield s :=
  Finset.sum_nonneg (fun n _ => L.emissionContribution_nonneg n)

/-- 判据（任意参考能级）：`s` 以上各能级的发射贡献之和为零当且仅当 `s` 以上每个能级
的辐射率为零。这是解包核心在 `I = upperLevels s` 上的实例；它不要求 `s` 是最低发射
能级，卡片陈述是它在最低发射能级处的特化（见 `Statements`）。

Criterion relative to an arbitrary reference level: the sum of the emission
contributions of the levels above `s` vanishes iff every level above `s` has
zero radiative rate. This is the structure-free core instantiated at
`I = upperLevels s`; it does not require `s` to be the lowest emitting level,
and the card statement is its specialization at the lowest emitting level (see
`Statements`). -/
theorem upperYield_eq_zero_iff_of_lt (L : LevelSystem N) (s : Fin N) :
    L.upperYield s = 0 ↔ ∀ n : Fin N, s < n → L.rad n = 0 := by
  rw [upperYield_eq_sum]
  refine (yieldsSum_eq_zero_iff (rad := L.rad) (ic := L.ic) (I := upperLevels s)
    (fun n _ => L.rad_nonneg n) (fun n _ => L.ic_nonneg n)).trans ?_
  constructor
  · intro h n hn
    exact h n (mem_upperLevels.mpr hn)
  · intro h n hn
    exact h n (mem_upperLevels.mp hn)

theorem upper_rad_eq_zero_of_upperYield_eq_zero (L : LevelSystem N) (s : Fin N)
    (h : L.upperYield s = 0) : ∀ n : Fin N, s < n → L.rad n = 0 :=
  (upperYield_eq_zero_iff_of_lt L s).mp h

theorem upperYield_eq_zero_of_upper_rad_eq_zero (L : LevelSystem N) (s : Fin N)
    (h : ∀ n : Fin N, s < n → L.rad n = 0) : L.upperYield s = 0 :=
  (upperYield_eq_zero_iff_of_lt L s).mpr h

/-- 正形式：`upperYield` 为正当且仅当 `s` 以上存在辐射率非零的能级（即 Kasha 规则
的例外情形恰好是高能级发射产额为正的体系）。

Positive form: `upperYield` is positive iff some level above `s` has nonzero
radiative rate (exceptions to Kasha's rule are exactly the systems with
positive upper-level emission yield). -/
theorem upperYield_pos_iff (L : LevelSystem N) (s : Fin N) :
    0 < L.upperYield s ↔ ∃ n : Fin N, s < n ∧ L.rad n ≠ 0 := by
  constructor
  · intro h
    by_contra hcon
    have h0 : ∀ n : Fin N, s < n → L.rad n = 0 := by
      intro n hn
      by_contra hne
      exact hcon ⟨n, hn, hne⟩
    have h1 : L.upperYield s = 0 := upperYield_eq_zero_of_upper_rad_eq_zero L s h0
    exact lt_irrefl _ (h.trans_le (le_of_eq h1))
  · rintro ⟨n, hn, hne⟩
    refine Finset.sum_pos' (s := upperLevels s) (f := L.emissionContribution)
      (fun m _ => L.emissionContribution_nonneg m) ?_
    exact ⟨n, mem_upperLevels.mpr hn,
      (emissionContribution_pos_iff L n).mpr (lt_of_le_of_ne (L.rad_nonneg n) (Ne.symm hne))⟩

/-! ### 最低发射能级 / The lowest emitting level -/

theorem isLowestEmitting_iff (L : LevelSystem N) (s : Fin N) :
    L.IsLowestEmitting s ↔
      (L.emissionContribution s ≠ 0 ∧ ∀ n : Fin N, n < s → L.emissionContribution n = 0) := by
  unfold IsLowestEmitting
  simp [emissionContribution_eq_zero_iff]

/-- 最低发射能级唯一。
The lowest emitting level is unique. -/
theorem isLowestEmitting_unique {L : LevelSystem N} {s s' : Fin N}
    (hs : L.IsLowestEmitting s) (hs' : L.IsLowestEmitting s') : s = s' := by
  have key : ∀ a b : Fin N, L.IsLowestEmitting a → L.IsLowestEmitting b → a ≤ b := by
    intro a b ha hb
    rcases lt_or_ge b a with hlt | hge
    · exact absurd (ha.2 b hlt) hb.1
    · exact hge
  exact le_antisymm (key s s' hs hs') (key s' s hs' hs)

/-- 只要存在发射能级，最低发射能级就存在。
The lowest emitting level exists whenever some level emits. -/
theorem exists_isLowestEmitting (L : LevelSystem N) (h : ∃ n : Fin N, L.rad n ≠ 0) :
    ∃ s : Fin N, L.IsLowestEmitting s := by
  classical
  have hne : (Finset.univ.filter (fun n => L.rad n ≠ 0) : Finset (Fin N)).Nonempty := by
    rw [Finset.filter_nonempty_iff]
    simpa using h
  obtain ⟨s, hs, hmin⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun n => L.rad n ≠ 0)) id hne
  refine ⟨s, ?_, fun n hn => ?_⟩
  · exact (Finset.mem_filter.mp hs).2
  · by_contra hcon
    have hmem : n ∈ Finset.univ.filter (fun n => L.rad n ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ n, hcon⟩
    have hle : s ≤ n := hmin n hmem
    exact absurd (lt_of_le_of_lt hle hn) (lt_irrefl s)

theorem exists_unique_isLowestEmitting (L : LevelSystem N) (h : ∃ n : Fin N, L.rad n ≠ 0) :
    ∃! s : Fin N, L.IsLowestEmitting s := by
  obtain ⟨s, hs⟩ := exists_isLowestEmitting L h
  exact ⟨s, hs, fun s' hs' => isLowestEmitting_unique hs' hs⟩

end LevelSystem

end

end Kasha
