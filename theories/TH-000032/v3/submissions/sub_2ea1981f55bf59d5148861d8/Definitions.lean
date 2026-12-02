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
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin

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
