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
import Proofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
