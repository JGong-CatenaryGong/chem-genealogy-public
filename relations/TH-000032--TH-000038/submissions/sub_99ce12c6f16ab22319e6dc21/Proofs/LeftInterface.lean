/-
  Source-annotated interface copy — Theory TH-000032 (Kasha Rule / Kasha 规则).
  theory_no: TH-000032
  version: 3
  submission_id: sub_2ea1981f55bf59d5148861d8
  repo_path: theories/TH-000032/v3/submissions/sub_2ea1981f55bf59d5148861d8
  repo_commit: bfbfa18da006b1ccce11bc8633d7bddb7631c465

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Basic.lean`, `Proofs.lean` and `Statements.lean`
  (declaration names, signatures and proof texts preserved).  Only the
  module-level `import` lines were lifted to the top of this file and the
  artifact-local imports (`Definitions`, `Proofs`, `Proofs.Basic`) were dropped
  because the three source modules form one interface module here.  No
  declaration is altered.

-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
  Theory TH-000032 — Kasha Rule (Kasha 规则)
  Definitions module / 定义模块.

  Theory Card (statement_en): For a level system with nonnegative radiative
  rates rad_n and internal-conversion rates ic_n, and positive total decay
  rad_n+ic_n for 1≤n≤N, define the upper-level emission yield as the sum of
  emission contributions from levels above the lowest emitting level. Kasha
  behavior holds if and only if every upper-level radiative rate is zero;
  equivalently upperYield=0. The statement is a level-kinetics characterization
  under the stated positivity assumptions; it does not explain the microscopic
  origin of fast internal conversion or apply universally to all molecules.

  Theory Card (statement_zh): 对具有非负辐射率 rad_n 与内转换率 ic_n 的能级体系，
  若 1≤n≤N 时总衰变率 rad_n+ic_n 均为正，则把高能级发射产额定义为最低发射能级
  以上各能级发射贡献之和。Kasha 行为成立当且仅当所有高能级辐射率为零，等价地
  upperYield=0。该陈述是在所述正性假设下的能级动力学刻画，不解释快速内转换的
  微观起源，也不普遍适用于所有分子。

  Model fixed in this module / 本模块固定的模型:
  * `LevelSystem N` — the level system: `N` levels indexed by `n : Fin N`
    (the card's levels `1 ≤ n ≤ N`; the term `⟨k, _⟩ : Fin N` is the card's
    level `k+1`), each carrying a radiative rate `rad n` and an
    internal-conversion rate `ic n`. The card's three hypotheses are explicit
    structure fields: `0 ≤ rad n`, `0 ≤ ic n`, `0 < rad n + ic n`;
  * `LevelSystem.totalDecay L n = L.rad n + L.ic n` — the total decay rate
    rad_n + ic_n;
  * `LevelSystem.emissionContribution L n = L.rad n / L.totalDecay n` — the
    emission contribution (intrinsic level quantum yield) rad_n/(rad_n+ic_n);
  * `upperLevels s = Finset.Ioi s` — the levels strictly above `s`;
  * `LevelSystem.upperYield L s = ∑ n ∈ upperLevels s, L.emissionContribution n`
    — the upper-level emission yield, i.e. the sum of the emission
    contributions of the levels above `s`;
  * `LevelSystem.IsLowestEmitting L s` — `s` emits (nonzero radiative rate)
    and no level below `s` emits, i.e. `s` is the lowest emitting level;
  * `LevelSystem.KashaBehavior L s` — luminescence occurs only from `s`: every
    level other than `s` has vanishing emission contribution (the IUPAC Gold
    Book wording of Kasha's rule cited by the card).

  The card does not spell out the formula of an "emission contribution", of
  "the lowest emitting level", or of "Kasha behavior"; the artifact fixes the
  standard readings above and records them in `report.json.premise_gaps`. No
  other premise is added.

  Units and conventions / 单位与约定: `rad n` and `ic n` are first-order rate
  constants (s⁻¹); the emission contribution and the upper-level emission
  yield are dimensionless. All Lean quantities are real numbers in this
  coherent unit system; no unit conversion or standard state is needed.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No shared kernel module defines a level system carrying decay rates (the
  kernel's `SpectralModel` is a bare energy ladder without rates), so this
  module imports only the minimal Mathlib modules it uses; the umbrella
  `Mathlib` module is deliberately avoided.
-/

namespace Kasha

open scoped BigOperators

noncomputable section

/-- 能级体系（中文）：`N` 个能级 `n : Fin N`（对应卡片的能级 `1 ≤ n ≤ N`，
项 `⟨k, _⟩ : Fin N` 即卡片的第 `k+1` 个能级），每个能级带有辐射率 `rad n`
与内转换率 `ic n`。卡片的三条假设是显式结构字段：`rad n`、`ic n` 非负，
且总衰变率 `rad n + ic n` 为正。

Level system: `N` levels indexed by `n : Fin N` (the card's levels
`1 ≤ n ≤ N`; the term `⟨k, _⟩ : Fin N` is the card's level `k+1`), each
carrying a radiative rate `rad n` and an internal-conversion rate `ic n`.
The card's three hypotheses are explicit structure fields: `rad n` and `ic n`
are nonnegative and the total decay rate `rad n + ic n` is positive. -/
structure LevelSystem (N : ℕ) where
  /-- 辐射率 `rad_n`（一级速率常数）。
  Radiative rate `rad_n` (a first-order rate constant). -/
  rad : Fin N → ℝ
  /-- 内转换率 `ic_n`（一级速率常数）。
  Internal-conversion rate `ic_n` (a first-order rate constant). -/
  ic : Fin N → ℝ
  rad_nonneg : ∀ n, 0 ≤ rad n
  ic_nonneg : ∀ n, 0 ≤ ic n
  total_pos : ∀ n, 0 < rad n + ic n

/-- 高能级集合（中文）：严格位于能级 `s` 之上的所有能级，即 `{n | s < n}`。

Upper levels: all levels strictly above level `s`, i.e. `{n | s < n}`. -/
def upperLevels {N : ℕ} (s : Fin N) : Finset (Fin N) :=
  Finset.Ioi s

namespace LevelSystem

/-- 总衰变率（中文）：能级 `n` 的总衰变率 `rad_n + ic_n`。

Total decay rate: the total decay rate `rad_n + ic_n` of level `n`. -/
def totalDecay (L : LevelSystem N) (n : Fin N) : ℝ :=
  L.rad n + L.ic n

/-- 发射贡献（中文）：能级 `n` 的发射贡献（本征能级量子产额）
`rad_n / (rad_n + ic_n)`。由卡片的正性假设，它是介于 0 与 1 之间的无量纲分数。

Emission contribution: the emission contribution (intrinsic level quantum
yield) `rad_n / (rad_n + ic_n)` of level `n`. By the card's positivity
hypothesis it is a dimensionless fraction between 0 and 1. -/
def emissionContribution (L : LevelSystem N) (n : Fin N) : ℝ :=
  L.rad n / L.totalDecay n

/-- 高能级发射产额（中文）：能级 `s` 以上各能级发射贡献之和
`∑_{n > s} rad_n / (rad_n + ic_n)`。当 `s` 是最低发射能级时，它正是卡片所定义的
高能级发射产额 `upperYield`。

Upper-level emission yield: the sum `∑_{n > s} rad_n / (rad_n + ic_n)` of
the emission contributions of the levels above `s`. When `s` is the lowest
emitting level this is exactly the upper-level emission yield `upperYield`
defined by the card. -/
def upperYield (L : LevelSystem N) (s : Fin N) : ℝ :=
  ∑ n ∈ upperLevels s, L.emissionContribution n

/-- 最低发射能级（中文）：`s` 发射（辐射率非零），且严格低于 `s` 的能级都不发射。

Lowest emitting level: `s` emits (nonzero radiative rate) and no level
strictly below `s` emits. -/
def IsLowestEmitting (L : LevelSystem N) (s : Fin N) : Prop :=
  L.rad s ≠ 0 ∧ ∀ n : Fin N, n < s → L.rad n = 0

/-- Kasha 行为（中文）：发光只来自能级 `s`，即除 `s` 以外的每个能级的发射贡献为零。
这对应卡片参考文献 IUPAC Gold Book 对 Kasha 规则的表述——"多原子分子实体仅以可观的
产额从给定多重度的最低激发态发光"；卡片陈述把它称作"Kasha 行为成立"。

Kasha behavior: luminescence occurs only from level `s`, i.e. every level
other than `s` has vanishing emission contribution. This mirrors the card's
reference (IUPAC Gold Book): polyatomic molecular entities luminesce with
appreciable yield only from the lowest excited state of a given multiplicity;
the card statement phrases this as "Kasha behavior holds". -/
def KashaBehavior (L : LevelSystem N) (s : Fin N) : Prop :=
  ∀ n : Fin N, n ≠ s → L.emissionContribution n = 0

end LevelSystem

end

end Kasha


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


/-
  Theory TH-000032 — Kasha Rule (Kasha 规则)
  Proofs hub module / 证明枢纽模块.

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

  `Proofs.Basic` contains the complete proof infrastructure: the structure-free
  core `yieldsSum_eq_zero_iff` (the unwrapped form of the criterion, with every
  hypothesis an explicit argument), the lemmas on total decay rates, emission
  contributions and upper-level emission yields, the criterion relative to an
  arbitrary reference level, and the existence and uniqueness of the lowest
  emitting level. This hub module re-exports it; the card-level primary theorem
  `upperYield_eq_zero_iff`, its equivalent forms, and the concrete
  non-triviality witnesses are stated in `Statements`.

  No new physical premise is introduced here.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/


/-
  Theory TH-000032 — Kasha Rule (Kasha 规则)
  Statements module / 陈述模块: the card-level theorems and the concrete
  non-triviality witnesses.

  Theory Card (statement_en): For a level system with nonnegative radiative
  rates rad_n and internal-conversion rates ic_n, and positive total decay
  rad_n+ic_n for 1≤n≤N, define the upper-level emission yield as the sum of
  emission contributions from levels above the lowest emitting level. Kasha
  behavior holds if and only if every upper-level radiative rate is zero;
  equivalently upperYield=0. The statement is a level-kinetics characterization
  under the stated positivity assumptions; it does not explain the microscopic
  origin of fast internal conversion or apply universally to all molecules.

  Theory Card (statement_zh): 对具有非负辐射率 rad_n 与内转换率 ic_n 的能级体系，
  若 1≤n≤N 时总衰变率 rad_n+ic_n 均为正，则把高能级发射产额定义为最低发射能级
  以上各能级发射贡献之和。Kasha 行为成立当且仅当所有高能级辐射率为零，等价地
  upperYield=0。该陈述是在所述正性假设下的能级动力学刻画，不解释快速内转换的
  微观起源，也不普遍适用于所有分子。

  Card-level statements / 卡片级陈述 (all relative to a lowest emitting level
  `s`, `hs : L.IsLowestEmitting s`):
  * `upperYield_eq_zero_iff` (primary / 主定理) — "every upper-level radiative
    rate is zero; equivalently upperYield = 0":
    `L.upperYield s = 0 ↔ ∀ n, s < n → L.rad n = 0`;
  * `kasha_criterion` — "Kasha behavior holds iff every upper-level radiative
    rate is zero": `L.KashaBehavior s ↔ ∀ n, s < n → L.rad n = 0`;
  * `kashaBehavior_iff_upperYield_eq_zero` — "Kasha behavior holds; equivalently
    upperYield = 0": `L.KashaBehavior s ↔ L.upperYield s = 0`;
  * `not_kashaBehavior_iff` — exceptions to the rule are exactly the systems
    with an upper level carrying a radiative channel.

  Non-triviality witnesses / 非平凡性见证 (`Kasha.Examples`): a Kasha-compliant
  system and an anti-Kasha system, both satisfying every card hypothesis, with
  explicitly computed yields; a system whose lowest emitting level is not the
  first level; a nonemptiness witness for every `N`; and a bare rate table with
  a negative entry for which the criterion fails, showing that the sign
  hypotheses are essential.

  No new physical premise is introduced here.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace Kasha

open scoped BigOperators

noncomputable section

namespace LevelSystem

/-- Kasha 判据（中文）：设 `s` 是能级体系 `L` 的最低发射能级，则 Kasha 行为
（发光只来自 `s`）成立当且仅当 `s` 以上每个能级的辐射率为零。正向用到"发射贡献为零
则辐射率为零"（需要卡片的速率非负假设）；反向对低于 `s` 的能级用到"最低发射能级"
的定义，对高于 `s` 的能级是 `0 / x = 0`。

Kasha's criterion: if `s` is the lowest emitting level of the level system
`L`, Kasha behavior (luminescence only from `s`) holds if and only if every
level above `s` has zero radiative rate. The forward direction uses that a
vanishing emission contribution forces a vanishing radiative rate (this needs
the card's nonnegativity hypothesis); the backward direction uses the
definition of the lowest emitting level for the levels below `s` and `0 / x = 0`
for the levels above `s`. -/
theorem kasha_criterion (L : LevelSystem N) (s : Fin N) (hs : L.IsLowestEmitting s) :
    L.KashaBehavior s ↔ ∀ n : Fin N, s < n → L.rad n = 0 := by
  constructor
  · intro h n hn
    exact (emissionContribution_eq_zero_iff L n).mp (h n (ne_of_gt hn))
  · intro h n hn
    rcases lt_or_ge n s with hlt | hge
    · exact (emissionContribution_eq_zero_iff L n).mpr (hs.2 n hlt)
    · exact (emissionContribution_eq_zero_iff L n).mpr
        (h n (lt_of_le_of_ne hge (Ne.symm hn)))

theorem upper_rad_eq_zero_of_kashaBehavior (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) (h : L.KashaBehavior s) :
    ∀ n : Fin N, s < n → L.rad n = 0 :=
  (kasha_criterion L s hs).mp h

theorem kashaBehavior_of_upper_rad_eq_zero (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) (h : ∀ n : Fin N, s < n → L.rad n = 0) :
    L.KashaBehavior s :=
  (kasha_criterion L s hs).mpr h

/-- 等价形式（中文）：Kasha 行为成立当且仅当高能级发射产额为零（卡片所说的
"等价地 upperYield=0"）。

Equivalent form: Kasha behavior holds iff the upper-level emission yield
vanishes (the card's "equivalently upperYield=0"). -/
theorem kashaBehavior_iff_upperYield_eq_zero (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) :
    L.KashaBehavior s ↔ L.upperYield s = 0 :=
  (kasha_criterion L s hs).trans (upperYield_eq_zero_iff_of_lt L s).symm

/-- 主定理（中文）：Kasha 规则在卡片能级模型中的判据。设 `s` 是能级体系 `L` 的最低发射
能级，则高能级发射产额为零当且仅当 `s` 以上每个能级的辐射率为零——即卡片所说的
"所有高能级辐射率为零，等价地 upperYield=0"。证明把两侧都化为 Kasha 行为：产额一侧
用到"非负项之和为零则每项为零"与最低发射能级以下能级不发射的定义，辐射率一侧用到
"发射贡献为零当且仅当辐射率为零"（需要卡片的速率非负假设）。

Primary theorem: the criterion of Kasha's rule in the card's level model. If
`s` is the lowest emitting level of the level system `L`, the upper-level
emission yield vanishes if and only if every level above `s` has zero radiative
rate — the card's "every upper-level radiative rate is zero; equivalently
upperYield=0". The proof reduces both sides to Kasha behavior: the yield side
uses that a sum of nonnegative terms vanishes only when each term does,
together with the definition of the lowest emitting level for the levels below
`s`; the rate side uses that the emission contribution vanishes iff the
radiative rate does (this needs the card's nonnegativity hypothesis). -/
theorem upperYield_eq_zero_iff (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) :
    L.upperYield s = 0 ↔ ∀ n : Fin N, s < n → L.rad n = 0 :=
  (kashaBehavior_iff_upperYield_eq_zero L s hs).symm.trans (kasha_criterion L s hs)

theorem kashaBehavior_of_upperYield_eq_zero (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) (h : L.upperYield s = 0) :
    L.KashaBehavior s :=
  (kashaBehavior_iff_upperYield_eq_zero L s hs).mpr h

theorem upperYield_eq_zero_of_kashaBehavior (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) (h : L.KashaBehavior s) :
    L.upperYield s = 0 :=
  (kashaBehavior_iff_upperYield_eq_zero L s hs).mp h

/-- 例外形式（中文）：Kasha 行为不成立当且仅当 `s` 以上存在辐射率非零的能级。
结合 `upperYield_pos_iff`，Kasha 规则的例外情形恰是高能级发射产额为正的体系。

Exception form: Kasha behavior fails iff some level above `s` has nonzero
radiative rate. Combined with `upperYield_pos_iff`, exceptions to Kasha's rule
are exactly the systems with positive upper-level emission yield. -/
theorem not_kashaBehavior_iff (L : LevelSystem N) (s : Fin N)
    (hs : L.IsLowestEmitting s) :
    ¬ L.KashaBehavior s ↔ ∃ n : Fin N, s < n ∧ L.rad n ≠ 0 := by
  rw [kasha_criterion L s hs]
  simp

end LevelSystem

/-! ### 非平凡性见证 / Non-triviality witnesses -/

namespace Examples

/-- 满足 Kasha 规则的示例体系（中文）：`N = 3`，辐射率 `rad = (1, 0, 0)`，内转换率
`ic = (1, 1, 1)`。能级 1 的发射贡献为 `1/2`；能级 2、3 没有辐射通道。三个能级的总衰变率
都为正，因此满足卡片的全部假设。

Kasha-compliant example: `N = 3`, radiative rates `rad = (1, 0, 0)`,
internal-conversion rates `ic = (1, 1, 1)`. Level 1 has emission contribution
`1/2`; levels 2 and 3 have no radiative channel. Every level has positive total
decay rate, so all card hypotheses hold. -/
def kashaSystem : LevelSystem 3 where
  rad := fun n => if n = 0 then 1 else 0
  ic := fun _ => 1
  rad_nonneg := by intro n; split <;> norm_num
  ic_nonneg := by intro n; norm_num
  total_pos := by intro n; split <;> norm_num

theorem kashaSystem_isLowestEmitting : kashaSystem.IsLowestEmitting 0 := by
  refine ⟨?_, fun n hn => ?_⟩
  · norm_num [kashaSystem]
  · exact absurd hn (not_lt_of_ge (Fin.zero_le n))

/-- 在 Kasha 示例体系中，最低发射能级（能级 1）自身的发射贡献为 `1/2`：Kasha 情形并非
"什么都不发射"的退化情形。

In the Kasha-compliant example the lowest emitting level (level 1) itself has
emission contribution `1/2`: the Kasha case is not the degenerate case in which
nothing emits at all. -/
theorem kashaSystem_lowest_emits : kashaSystem.emissionContribution 0 = 1 / 2 := by
  norm_num [LevelSystem.emissionContribution, LevelSystem.totalDecay, kashaSystem]

/-- Kasha 示例体系的高能级发射产额经直接计算为 `0`。
The upper-level emission yield of the Kasha-compliant example, computed
directly, is `0`. -/
theorem kashaSystem_upperYield : kashaSystem.upperYield 0 = 0 := by
  have h : (upperLevels (0 : Fin 3)) = {1, 2} := by decide
  rw [LevelSystem.upperYield, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [LevelSystem.emissionContribution, LevelSystem.totalDecay, kashaSystem]

theorem kashaSystem_kashaBehavior : kashaSystem.KashaBehavior 0 :=
  LevelSystem.kashaBehavior_of_upperYield_eq_zero kashaSystem 0 kashaSystem_isLowestEmitting
    kashaSystem_upperYield

/-- 反 Kasha 示例体系（中文）：`N = 3`，辐射率 `rad = (1, 1, 0)`，内转换率
`ic = (1, 1, 1)`。能级 1、2 的发射贡献均为 `1/2`，能级 3 没有辐射通道。它同样满足卡片的
全部假设（非负性与正总衰变率），但能级 2 在最低发射能级 1 之上仍有辐射通道，高能级
发射产额为 `1/2 > 0`——这是 Kasha 规则的一个例外情形。

Anti-Kasha example: `N = 3`, radiative rates `rad = (1, 1, 0)`,
internal-conversion rates `ic = (1, 1, 1)`. Levels 1 and 2 both have emission
contribution `1/2`; level 3 has no radiative channel. It satisfies every card
hypothesis (nonnegativity and positive total decay), yet level 2 above the
lowest emitting level 1 keeps a radiative channel and the upper-level emission
yield is `1/2 > 0` — an exception to Kasha's rule. -/
def antiKashaSystem : LevelSystem 3 where
  rad := fun n => if n = 2 then 0 else 1
  ic := fun _ => 1
  rad_nonneg := by intro n; split <;> norm_num
  ic_nonneg := by intro n; norm_num
  total_pos := by intro n; split <;> norm_num

theorem antiKashaSystem_isLowestEmitting : antiKashaSystem.IsLowestEmitting 0 := by
  refine ⟨?_, fun n hn => ?_⟩
  · norm_num [antiKashaSystem]
  · exact absurd hn (not_lt_of_ge (Fin.zero_le n))

/-- 反 Kasha 体系中，最低发射能级之上的能级 2 辐射率为 `1 ≠ 0`。
In the anti-Kasha example the level 2 above the lowest emitting level has
radiative rate `1 ≠ 0`. -/
theorem antiKashaSystem_upper_rad_ne_zero : antiKashaSystem.rad 1 ≠ 0 := by
  norm_num [antiKashaSystem]

/-- 反 Kasha 体系的高能级发射产额经直接计算为 `1/2`。
The upper-level emission yield of the anti-Kasha example, computed directly,
is `1/2`. -/
theorem antiKashaSystem_upperYield : antiKashaSystem.upperYield 0 = 1 / 2 := by
  have h : (upperLevels (0 : Fin 3)) = {1, 2} := by decide
  rw [LevelSystem.upperYield, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [LevelSystem.emissionContribution, LevelSystem.totalDecay, antiKashaSystem]

theorem antiKashaSystem_not_kashaBehavior : ¬ antiKashaSystem.KashaBehavior 0 := by
  intro h
  exact antiKashaSystem_upper_rad_ne_zero
    (LevelSystem.upper_rad_eq_zero_of_kashaBehavior antiKashaSystem 0
      antiKashaSystem_isLowestEmitting h 1 (by decide))

/-- 最低发射能级不是第一个能级的体系（中文）：`N = 3`，辐射率 `rad = (0, 1, 0)`，内转换率
`ic = (1, 1, 1)`。能级 1 不发射，能级 2 是最低发射能级，能级 3 没有辐射通道。

A system whose lowest emitting level is not the first level: `N = 3`, radiative
rates `rad = (0, 1, 0)`, internal-conversion rates `ic = (1, 1, 1)`. Level 1
does not emit, level 2 is the lowest emitting level, and level 3 has no
radiative channel. -/
def shiftedSystem : LevelSystem 3 where
  rad := fun n => if n = 1 then 1 else 0
  ic := fun _ => 1
  rad_nonneg := by intro n; split <;> norm_num
  ic_nonneg := by intro n; norm_num
  total_pos := by intro n; split <;> norm_num

theorem shiftedSystem_zero_not_emits : shiftedSystem.rad 0 = 0 := by
  norm_num [shiftedSystem]

theorem shiftedSystem_isLowestEmitting : shiftedSystem.IsLowestEmitting 1 := by
  refine ⟨?_, fun n hn => ?_⟩
  · norm_num [shiftedSystem]
  · have hn0 : n = 0 := by omega
    rw [hn0]
    exact shiftedSystem_zero_not_emits

theorem shiftedSystem_upperYield : shiftedSystem.upperYield 1 = 0 := by
  have h : (upperLevels (1 : Fin 3)) = {2} := by decide
  rw [LevelSystem.upperYield, h, Finset.sum_singleton]
  norm_num [LevelSystem.emissionContribution, LevelSystem.totalDecay, shiftedSystem]

/-- 均匀体系（中文）：对任意 `N`，所有能级的辐射率与内转换率都为 `1`。它满足卡片的全部
假设，是结构 `LevelSystem N` 对每个 `N` 都非空的见证（实例化定理）；每个能级的发射贡献
都是 `1/2`，因此高能级发射产额等于高能级数目的一半。

Uniform system: for every `N`, all levels have radiative and
internal-conversion rate `1`. It satisfies all card hypotheses and witnesses
that `LevelSystem N` is nonempty for every `N` (the instantiation theorem);
every level has emission contribution `1/2`, so the upper-level emission yield
equals half the number of upper levels. -/
def uniformSystem (N : ℕ) : LevelSystem N where
  rad := fun _ => 1
  ic := fun _ => 1
  rad_nonneg := fun n => by norm_num
  ic_nonneg := fun n => by norm_num
  total_pos := fun n => by norm_num

theorem nonempty (N : ℕ) : Nonempty (LevelSystem N) :=
  ⟨uniformSystem N⟩

theorem uniformSystem_upperYield (N : ℕ) (s : Fin N) :
    (uniformSystem N).upperYield s = ((upperLevels s).card : ℝ) / 2 := by
  rw [LevelSystem.upperYield]
  have h : ∀ n ∈ upperLevels s, (uniformSystem N).emissionContribution n = 1 / 2 := by
    intro n _
    norm_num [LevelSystem.emissionContribution, LevelSystem.totalDecay, uniformSystem]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

/-- 不加非负性假设时判据失效（中文）：裸速率表 `cancellingRad = (1, 1, 1)`、
`cancellingIc = (0, 1, -3)`（参考能级为能级 1）中，能级 2 的发射贡献为 `1/2`，能级 3 的
发射贡献为 `1/(1-3) = -1/2`，二者相消，发射贡献之和为 `0`，但两个高能级的辐射率都为
`1 ≠ 0`。这说明解包核心的非负性假设是必需的：主定理不是重言式，其证明必须用到卡片的
符号假设。

The criterion fails without nonnegativity: for the bare rate table
`cancellingRad = (1, 1, 1)`, `cancellingIc = (0, 1, -3)` (reference level 1),
level 2 has emission contribution `1/2` and level 3 has emission contribution
`1/(1-3) = -1/2`; they cancel, so the sum of emission contributions is `0`
although both upper levels have radiative rate `1 ≠ 0`. Hence the nonnegativity
hypotheses of the structure-free core are essential: the primary theorem is not
a tautology and its proof must use the card's sign hypotheses. -/
def cancellingRad : Fin 3 → ℝ :=
  fun _ => 1

def cancellingIc : Fin 3 → ℝ :=
  fun n => if n = 0 then 0 else if n = 1 then 1 else -3

theorem counterexample_without_nonneg :
    (∑ n ∈ upperLevels (0 : Fin 3), cancellingRad n / (cancellingRad n + cancellingIc n)) = 0
      ∧ ¬ ∀ n ∈ upperLevels (0 : Fin 3), cancellingRad n = 0 := by
  have h : (upperLevels (0 : Fin 3)) = {1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]
  constructor
  · norm_num [cancellingRad, cancellingIc]
  · intro h
    have h1 : cancellingRad 1 = 0 := h 1 (by decide)
    norm_num [cancellingRad] at h1

end Examples

end

end Kasha
