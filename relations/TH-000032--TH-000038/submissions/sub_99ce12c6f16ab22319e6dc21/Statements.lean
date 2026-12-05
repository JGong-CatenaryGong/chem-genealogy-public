/-
  ChemRelation — main relation statements between

  * TH-000032 "Kasha Rule" (Kasha 规则), card-level result
    `Kasha.LevelSystem.upperYield_eq_zero_iff` (the upper-level emission yield
    vanishes iff every level above the lowest emitting level has zero
    radiative rate), and
  * TH-000038 "Stern-Volmer Quenching" (Stern–Volmer 猝灭理论), card-level
    result `SternVolmer.sternVolmer_ratio_eq` (for `k0 ≠ 0`,
    `I0/I = (k0 + kq q)/k0 = 1 + K_SV q`),

  composed under the explicit bridge premises of `Definitions.lean`.

  ## What is and is not claimed

  The two accepted theories describe two different quantities in two different
  models: on the left a *dimensionless* level quantum yield
  `rad_n/(rad_n+ic_n)` and the sum of such yields over the levels above the
  lowest emitting level; on the right a *dimensionless* ratio of total decay
  rates `(k0+kq q)/k0`.  Neither card mentions the other.

  What is proved here, under the explicit bridge premises B1–B4:

  * `ChemRelation.Result` — the composition itself: the Stern–Volmer ratio is
    exactly the factor by which dynamic quenching reduces the emission
    contribution (quantum yield) of the lowest emitting level, and the Kasha
    criterion — both as a vanishing yield and as Kasha behavior — is
    *invariant* under dynamic quenching;
  * `ChemRelation.upperYield_scaled` — under the uniform-total-decay
    premise B4 the whole upper-level yield is scaled by the same
    Stern–Volmer factor;
  * `ChemRelation.boundary_uniformity_is_essential` and
    `ChemRelation.boundary_nonemitting_ratio_degenerates` — the boundary
    points: B4 is genuinely needed, and the ratio form genuinely needs an
    emitting level;
  * `ChemRelation.distinguishability` — the two criteria are *not*
    interchangeable: the Kasha verdict does not move with the quencher
    concentration, whereas the Stern–Volmer ratio does.

  Nothing here claims that quenching creates or destroys Kasha behavior, that
  any real molecule satisfies either criterion, or that the two theories can
  be substituted for one another.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

open Kasha
open SternVolmer

noncomputable section

variable {N : ℕ}

/-- 主结果（中文）：在桥前提 B1—B3 下，把动态猝灭加到左卡片的能级体系上之后，

1. 最低发射能级的"无猝灭量子产额 ÷ 有猝灭量子产额"恰好等于右卡片的 Stern–Volmer
   比值 `I0/I = (k0 + kq q)/k0`（此处 `k0 = rad_n + ic_n` 是该能级的总衰变率）；
2. 左卡片的高能级发射产额为零这一判据在猝灭前后完全一致；
3. 左卡片的 Kasha 行为判据在猝灭前后完全一致。

换言之：动态猝灭只按 Stern–Volmer 因子缩小发光的"多少"，不改变"哪一级发光"。

The main result: under bridge premises B1–B3, adding dynamic quenching to the
left card's level system gives

1. for the lowest emitting level, "unquenched quantum yield ÷ quenched
   quantum yield" is exactly the right card's Stern–Volmer ratio
   `I0/I = (k0 + kq q)/k0`, where `k0 = rad_n + ic_n` is that level's total
   decay rate;
2. the left card's criterion "the upper-level emission yield vanishes" is
   exactly the same before and after quenching;
3. the left card's Kasha-behavior criterion is exactly the same before and
   after quenching.

Dynamic quenching thus changes *how much* is emitted by the Stern–Volmer
factor, but not *which level* emits. -/
theorem Result {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N) (B : bridgePremise)
    (hs : L.IsLowestEmitting s) :
    (Kasha.LevelSystem.emissionContribution L s / quenchedEmissionContribution L B s
        = SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L s) B.kq B.q)
      ∧ ((quenchedSystem L B).upperYield s = 0 ↔ Kasha.LevelSystem.upperYield L s = 0)
      ∧ ((quenchedSystem L B).KashaBehavior s ↔ Kasha.LevelSystem.KashaBehavior L s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact emittingContributionRatio_eq_sv L B s hs.1
  · exact upperYield_zero_invariant L B s
  · exact kashaBehavior_invariant L B s

/-- 卡片级判据在桥下的保持（中文）：左卡片的两条零刻画判据（`upperYield = 0` 与
"所有高能级辐射率为零"）在猝灭前后给出同一个命题。

The card-level criteria are preserved by the bridge: the left card's two
zero-characterizations (`upperYield = 0` and "all upper-level radiative rates
vanish") say the same thing before and after quenching. -/
theorem criterion_card_form (L : Kasha.LevelSystem N) (s : Fin N) (B : bridgePremise) :
    ((quenchedSystem L B).upperYield s = 0 ↔ ∀ n : Fin N, s < n → L.rad n = 0) := by
  constructor
  · intro h
    have h' := (Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt (quenchedSystem L B) s).mp h
    intro n hn
    have hz := h' n hn
    rw [quenchedSystem_rad] at hz
    exact hz
  · intro h
    refine (Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt (quenchedSystem L B) s).mpr ?_
    intro n hn
    have hz := h n hn
    rw [← quenchedSystem_rad] at hz
    exact hz

/-! ### 边界引理 / Boundary lemmas -/

/-- 非均匀体系（中文）：`N = 2`，辐射率 `rad = (1, 1)`，内转换率
`ic = (1, 2)`。两个能级的总衰变率分别是 `2` 与 `3`，因此不满足桥前提 B4。

A non-uniform system: `N = 2`, radiative rates `rad = (1, 1)`,
internal-conversion rates `ic = (1, 2)`.  The two levels have total decay
rates `2` and `3`, so bridge premise B4 fails. -/
def nonUniformSystem : Kasha.LevelSystem 2 where
  rad := fun _ => 1
  ic := fun n => if n = 0 then 1 else 2
  rad_nonneg := fun n => by norm_num
  ic_nonneg := fun n => by split <;> norm_num
  total_pos := fun n => by split <;> norm_num

/-- 桥实例 `bridgeOne`（中文）：`kq = 1`、`q = 1`。

The bridge instance `bridgeOne`: `kq = 1`, `q = 1`. -/
def bridgeOne : bridgePremise :=
  ⟨1, 1, by norm_num, by norm_num⟩

/-- 桥实例 `bridgeThreeFour`（中文）：`kq = 3`、`q = 4`。

The bridge instance `bridgeThreeFour`: `kq = 3`, `q = 4`. -/
def bridgeThreeFour : bridgePremise :=
  ⟨3, 4, by norm_num, by norm_num⟩

/-- 边界引理（中文）：桥前提 B4（均匀总衰变率）是必要的。在非均匀体系中，
`upperYield_0 = 1/3`，而猝灭后 `upperYield_q = 1/4`；Stern–Volmer 因子（按最低
发射能级的 `k0 = 2` 计算）是 `3/2`，于是
`upperYield_q · (3/2) = 3/8 ≠ 1/3 = upperYield_0`。因此"整个高能级产额被同一个
Stern–Volmer 因子缩小"在非均匀体系中不成立。

Boundary lemma: bridge premise B4 (uniform total decay) is necessary.  In the
non-uniform system `upperYield_0 = 1/3` while `upperYield_q = 1/4`; the
Stern–Volmer factor computed at the lowest emitting level (`k0 = 2`) is
`3/2`, so `upperYield_q · (3/2) = 3/8 ≠ 1/3 = upperYield_0`.  Hence the
single-factor scaling of the upper-level yield does not hold without B4. -/
theorem boundary_uniformity_is_essential :
    (quenchedSystem nonUniformSystem bridgeOne).upperYield 0
        * SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay nonUniformSystem 0) 1 1
      ≠ nonUniformSystem.upperYield 0 := by
  have h : (Kasha.upperLevels (0 : Fin 2)) = {1} := by decide
  rw [quenchedSystem_upperYield, h, Finset.sum_singleton]
  rw [Kasha.LevelSystem.upperYield, h, Finset.sum_singleton]
  norm_num [quenchedEmissionContribution, quenchedTotalDecay, Kasha.LevelSystem.totalDecay,
    nonUniformSystem, bridgeOne, Kasha.LevelSystem.emissionContribution,
    SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]

/-- 边界引理（中文）：比值形式需要"能级确实发光"这一假设。在左卡片的 Kasha 示例
体系 `Kasha.Examples.kashaSystem` 中，能级 2 的辐射率为零，其发射贡献为零，
猝灭后仍为零，于是比值 `0/0` 在 Lean 的除零约定下退化为 `0`，而 Stern–Volmer
比值为 `2 > 0`。

Boundary lemma: the ratio form needs the emitting hypothesis.  In the left
card's Kasha example `Kasha.Examples.kashaSystem`, level 2 has zero radiative
rate, so its emission contribution is zero and stays zero under quenching; the
ratio `0/0` degenerates to `0` under Lean's division convention, while the
Stern–Volmer ratio is `2 > 0`. -/
theorem boundary_nonemitting_ratio_degenerates :
    Kasha.LevelSystem.emissionContribution Kasha.Examples.kashaSystem 1
        / quenchedEmissionContribution Kasha.Examples.kashaSystem bridgeOne 1
      ≠ SternVolmer.sternVolmerRatio
          (Kasha.LevelSystem.totalDecay Kasha.Examples.kashaSystem 1) 1 1 := by
  norm_num [Kasha.LevelSystem.emissionContribution, Kasha.LevelSystem.totalDecay,
    Kasha.Examples.kashaSystem, quenchedEmissionContribution, quenchedTotalDecay,
    bridgeOne, SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]

/-- 可区分性（中文）：两个理论的判据落在不同的"切片"上，不能互相替换。固定能级
体系与猝灭速率常数，猝灭剂浓度从 `q1` 变到 `q2 ≠ q1` 时，Kasha 判据的结果完全
不变（都是同一个零条件），而 Stern–Volmer 比值严格变化（右卡片的
`ratio_strictMono_of_pos`）。

Distinguishability: the two criteria live on different slices and cannot be
substituted for one another.  At fixed level system and quenching rate
constant, changing the quencher concentration from `q1` to `q2 ≠ q1` leaves
the Kasha verdict unchanged (it is the same zero condition) while the
Stern–Volmer ratio changes strictly (the right card's
`ratio_strictMono_of_pos`). -/
theorem distinguishability {N : ℕ} (L : Kasha.LevelSystem N) (s : Fin N) (kq q1 q2 : ℝ)
    (hkq : 0 < kq) (hk0 : 0 < Kasha.LevelSystem.totalDecay L s)
    (hq1 : 0 ≤ q1) (h12 : q1 ≤ q2) (hne : q1 ≠ q2) :
    ((quenchedSystem L ⟨kq, q1, le_of_lt hkq, hq1⟩).upperYield s = 0
        ↔ (quenchedSystem L ⟨kq, q2, le_of_lt hkq, le_trans hq1 h12⟩).upperYield s = 0)
      ∧ (SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L s) kq q1
          ≠ SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L s) kq q2) := by
  refine ⟨?_, ?_⟩
  · exact (upperYield_zero_invariant L ⟨kq, q1, le_of_lt hkq, hq1⟩ s).trans
      (upperYield_zero_invariant L ⟨kq, q2, le_of_lt hkq, le_trans hq1 h12⟩ s).symm
  · have hmono := SternVolmer.ratio_strictMono_of_pos (Kasha.LevelSystem.totalDecay L s) kq hk0 hkq
    have hlt : q1 < q2 := by
      by_contra hc
      exact hne (le_antisymm h12 (le_of_not_gt hc))
    exact fun h => (hmono hlt).ne h

/-! ### 具体见证 / Concrete witnesses -/

/-- 见证体系（中文）：`N = 2`，辐射率 `rad = (1, 1)`，内转换率 `ic = (1, 1)`。
两个能级的总衰变率都是 `2`，因此满足桥前提 B4。

The witness system: `N = 2`, radiative rates `rad = (1, 1)`,
internal-conversion rates `ic = (1, 1)`.  Both levels have total decay rate
`2`, so bridge premise B4 holds. -/
def witnessSystem : Kasha.LevelSystem 2 where
  rad := fun _ => 1
  ic := fun _ => 1
  rad_nonneg := fun n => by norm_num
  ic_nonneg := fun n => by norm_num
  total_pos := fun n => by norm_num

/-- 见证体系满足桥前提 B4（中文）：所有能级的总衰变率都等于能级 1 的总衰变率 `2`。

The witness system satisfies bridge premise B4: every level has the total decay
rate `2` of level 1. -/
theorem witness_uniformDecay : uniformDecayPremise witnessSystem 0 :=
  ⟨fun m => by
    have h1 : Kasha.LevelSystem.totalDecay witnessSystem m = 2 := by
      norm_num [Kasha.LevelSystem.totalDecay, witnessSystem]
    have h2 : Kasha.LevelSystem.totalDecay witnessSystem 0 = 2 := by
      norm_num [Kasha.LevelSystem.totalDecay, witnessSystem]
    linarith⟩

/-- 见证体系的最低发射能级（中文）：能级 1 发射（辐射率 `1 ≠ 0`），且没有更低的
能级。

The lowest emitting level of the witness system: level 1 emits (radiative rate
`1 ≠ 0`) and there is no lower level. -/
theorem witness_isLowestEmitting : witnessSystem.IsLowestEmitting 0 := by
  refine ⟨?_, ?_⟩
  · norm_num [witnessSystem]
  · intro n hn
    exact absurd hn (not_lt_of_ge (Fin.zero_le n))

/-- 见证体系的高能级发射产额（中文）：未猝灭时为 `1/2`（能级 2 的发射贡献
`1/(1+1)`）。

The upper-level emission yield of the witness system: `1/2` before quenching
(the emission contribution `1/(1+1)` of level 2). -/
theorem witness_upperYield : witnessSystem.upperYield 0 = 1 / 2 := by
  have h : (Kasha.upperLevels (0 : Fin 2)) = {1} := by decide
  rw [Kasha.LevelSystem.upperYield, h, Finset.sum_singleton]
  norm_num [Kasha.LevelSystem.emissionContribution, Kasha.LevelSystem.totalDecay, witnessSystem]

/-- 见证体系的 Stern–Volmer 比值（中文）：在 `kq = 3`、`q = 4`、`k0 = 2` 时为
`7 = (2 + 3·4)/2`。

The Stern–Volmer ratio of the witness system: `7 = (2 + 3·4)/2` for `kq = 3`,
`q = 4`, `k0 = 2`. -/
theorem witness_svRatio :
    SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay witnessSystem 0) 3 4 = 7 := by
  norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate,
    Kasha.LevelSystem.totalDecay, witnessSystem]

/-- 见证体系的猝灭后高能级发射产额（中文）：在 `kq = 3`、`q = 4` 时为 `1/14`。

The quenched upper-level emission yield of the witness system: `1/14` for
`kq = 3`, `q = 4`. -/
theorem witness_quenched_upperYield :
    (quenchedSystem witnessSystem bridgeThreeFour).upperYield 0 = 1 / 14 := by
  have h : (Kasha.upperLevels (0 : Fin 2)) = {1} := by decide
  rw [quenchedSystem_upperYield, h, Finset.sum_singleton]
  norm_num [quenchedEmissionContribution, quenchedTotalDecay, Kasha.LevelSystem.totalDecay,
    witnessSystem, bridgeThreeFour]

/-- 见证：桥的核心恒等式在具体数值上成立（中文）。未猝灭的高能级发射产额是 `1/2`，
Stern–Volmer 比值是 `7`，猝灭后的高能级发射产额是 `1/14`，于是
`1/14 · 7 = 1/2`。

Witness: the core bridge identity holds at concrete values.  The unquenched
upper-level emission yield is `1/2`, the Stern–Volmer ratio is `7`, the
quenched upper-level emission yield is `1/14`, and `1/14 · 7 = 1/2`. -/
theorem witness_main_identity :
    (quenchedSystem witnessSystem bridgeThreeFour).upperYield 0
        * SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay witnessSystem 0) 3 4
      = witnessSystem.upperYield 0 := by
  rw [witness_quenched_upperYield, witness_svRatio, witness_upperYield]
  norm_num

/-- 见证：均匀总衰变率下的产额缩放定理在具体数值上成立（中文）。

Witness: the upper-yield scaling theorem under the uniform-total-decay premise
holds at concrete values. -/
theorem witness_uniform_scaling :
    (quenchedSystem witnessSystem bridgeThreeFour).upperYield 0
        * SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay witnessSystem 0) 3 4
      = witnessSystem.upperYield 0 :=
  upperYield_mul_eq witnessSystem bridgeThreeFour 0 witness_uniformDecay

/-- 见证：Kasha 判据在动态猝灭下不变（中文）。见证体系满足 Kasha 行为，猝灭后仍然
满足。

Witness: the Kasha criterion is invariant under dynamic quenching.  The witness
system satisfies Kasha behavior and still does so after quenching. -/
theorem witness_criterion_invariant :
    (quenchedSystem witnessSystem bridgeThreeFour).KashaBehavior 0 ↔
      witnessSystem.KashaBehavior 0 :=
  kashaBehavior_invariant witnessSystem bridgeThreeFour 0

/-- 见证：动态猝灭不能"制造"Kasha 行为（中文）。左卡片的反 Kasha 示例体系
`Kasha.Examples.antiKashaSystem` 满足卡片的全部假设却不满足 Kasha 行为；猝灭后
它仍然不满足——猝灭只降低强度，不改变"哪一级发光"。

Witness: dynamic quenching cannot manufacture Kasha behavior.  The left card's
anti-Kasha example `Kasha.Examples.antiKashaSystem` satisfies every card
hypothesis yet fails Kasha behavior; after quenching it still fails — quenching
only lowers intensities, it does not change which level emits. -/
theorem witness_antiKasha_persists :
    ¬ (quenchedSystem Kasha.Examples.antiKashaSystem bridgeOne).KashaBehavior 0 := by
  intro h
  exact Kasha.Examples.antiKashaSystem_not_kashaBehavior
    ((kashaBehavior_invariant Kasha.Examples.antiKashaSystem bridgeOne 0).mp h)

/-- 见证：反 Kasha 体系猝灭后仍有正的高能级发射产额（中文）：未猝灭时为 `1/2`，
猝灭（`kq = 1`、`q = 1`）后为 `1/3 > 0`。

Witness: the anti-Kasha system still has a positive upper-level emission yield
after quenching: `1/2` before, `1/3 > 0` after (`kq = 1`, `q = 1`). -/
theorem witness_antiKasha_quenched_upperYield :
    (quenchedSystem Kasha.Examples.antiKashaSystem bridgeOne).upperYield 0 = 1 / 3 := by
  have h : (Kasha.upperLevels (0 : Fin 3)) = {1, 2} := by decide
  rw [quenchedSystem_upperYield, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [quenchedEmissionContribution, quenchedTotalDecay, Kasha.LevelSystem.totalDecay,
    Kasha.Examples.antiKashaSystem, bridgeOne]

end

end ChemRelation
