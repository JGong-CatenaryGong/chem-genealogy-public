/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000002 "Conical Intersection" (锥形交叉, namespace `CI`, version 3),
    interface copy `Proofs/LeftInterface.lean`, and
  * TH-000032 "Kasha Rule" (Kasha 规则, namespace `Kasha`, version 3),
    interface copy `Proofs/RightInterface.lean`.

  The two accepted card-level results live in different mathematical models:

  * left: the real symmetric two-state Hamiltonian
    $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$ has gap
    $\sqrt{(a-d)^2+4b^2}$, which vanishes iff $a=d$ and $b=0$
    (`CI.gap_eq_zero_iff`, `CI.conical_intersection_criterion`);
  * right: for a level system with nonnegative radiative and internal-conversion
    rates, the upper-level emission yield vanishes iff every level above the
    lowest emitting level has zero radiative rate
    (`Kasha.LevelSystem.upperYield_eq_zero_iff`).

  No literal identification of energies with rates is contained in either
  Theory Card.  This module therefore introduces only an *explicit formal
  encoding bridge* `GapRateBridge`: a two-level `Kasha.LevelSystem` in which the
  upper level's radiative rate is set equal to the CI gap (in one common
  numerical unit), level `0` is the lowest emitting level, and both
  internal-conversion rates are normalised to `1`.  This encoding is a formal
  comparison device, not a physical claim that an energy gap is a rate constant.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- 形式编码系统 `encodedSystem`（中文）：把 CI 二态模型 $(a,b,d)$ 编码为
Kasha 的二能级体系——能级 `0` 是最低发射能级，辐射率 `1`、内转换率 `1`；能级 `1`
的辐射率取为 CI 能隙 `CI.gap a b d`，内转换率取 `1`。这是一个显式的形式编码，
不是“能隙就是速率常数”的物理断言。

Formal encoded system: the CI two-state model $(a,b,d)$ is encoded as a
two-level Kasha system — level `0` is the lowest emitting level with radiative
rate `1` and internal-conversion rate `1`; level `1` has radiative rate equal to
the CI gap `CI.gap a b d` and internal-conversion rate `1`.  This is an explicit
formal encoding, not the physical assertion that an energy gap is a rate
constant. -/
noncomputable def encodedSystem (a b d : ℝ) : Kasha.LevelSystem 2 where
  rad n := if n = 0 then 1 else CI.gap a b d
  ic _ := 1
  rad_nonneg := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      exact CI.gap_nonneg a b d
  ic_nonneg := by
    intro n
    norm_num
  total_pos := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      have hg : 0 ≤ CI.gap a b d := CI.gap_nonneg a b d
      linarith

/-- 桥结构 `GapRateBridge`（中文）：显式桥前提的载体。字段 `rad_zero` 声明能级 `0`
是辐射率为 `1` 的最低发射能级；`rad_one` 声明能级 `1` 的辐射率等于 CI 能隙；
`ic_one` 声明两个能级的内转换率都规范化为 `1`。该结构是每条关系定理的显式假设，
不是全局公理。

The bridge structure carries the explicit bridge premises: `rad_zero` says level
`0` is the emitting level with radiative rate `1`; `rad_one` identifies the
radiative rate of level `1` with the CI gap; `ic_one` normalises both
internal-conversion rates to `1`.  It is an explicit hypothesis of every
relation theorem, never a global assumption. -/
structure GapRateBridge (a b d : ℝ) where
  /-- 编码后的二能级 Kasha 体系。The encoded two-level Kasha system. -/
  L : Kasha.LevelSystem 2
  /-- 桥前提 B1：能级 `0` 的辐射率为 `1`。Bridge B1: level `0` has rad = 1. -/
  rad_zero : L.rad 0 = 1
  /-- 桥前提 B2：能级 `1` 的辐射率等于 CI 能隙。Bridge B2: rad 1 = CI gap. -/
  rad_one : L.rad 1 = CI.gap a b d
  /-- 桥前提 B3：两个能级的内转换率都规范化为 `1`。Bridge B3: ic = 1. -/
  ic_one : ∀ n : Fin 2, L.ic n = 1

namespace GapRateBridge

variable {a b d : ℝ}

/-- 在桥下，能级 `0` 是最低发射能级（中文）：辐射率为 `1 ≠ 0`，且没有更低的能级。

Under the bridge, level `0` is the lowest emitting level: its radiative rate is
`1 ≠ 0` and there is no lower level. -/
theorem isLowestEmitting (B : GapRateBridge a b d) : B.L.IsLowestEmitting 0 := by
  refine ⟨?_, ?_⟩
  · rw [B.rad_zero]
    norm_num
  · intro n hn
    exact absurd hn (not_lt_of_ge (Fin.zero_le n))

/-- 桥下能级 `1` 的辐射率非负（中文）。

The radiative rate of level `1` is nonnegative under the bridge. -/
theorem rad_one_nonneg (B : GapRateBridge a b d) : 0 ≤ B.L.rad 1 := by
  rw [B.rad_one]
  exact CI.gap_nonneg a b d

end GapRateBridge

/-- 规范编码桥（中文）：对任意 $(a,b,d)$，由 `encodedSystem a b d` 给出一个满足全部
桥前提的 `GapRateBridge a b d`。它证明桥的非空性。

Canonical encoding bridge: for every $(a,b,d)$, `encodedSystem a b d` satisfies
all bridge fields, proving that `GapRateBridge a b d` is nonempty. -/
noncomputable def encodedBridge (a b d : ℝ) : GapRateBridge a b d where
  L := encodedSystem a b d
  rad_zero := by simp [encodedSystem]
  rad_one := by
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp [encodedSystem, h]
  ic_one := by
    intro n
    simp [encodedSystem]

end ChemRelation
