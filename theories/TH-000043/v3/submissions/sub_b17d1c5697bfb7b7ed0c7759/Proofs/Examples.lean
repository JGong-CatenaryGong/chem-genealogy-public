/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Proofs/Examples: the concrete witness cells of the non-triviality checks.

  Theory Card (statement_en): For a reversible electrochemical cell at
  temperature T>0 with R>0, F>0, electron transfer number n>0, and positive
  reaction quotient Q>0, combining ΔrG = ΔrG° + RT·ln Q with ΔrG = -nFE yields
  E = E° - (RT/nF)·ln Q. At Q=1, E=E°; E is strictly decreasing in Q>0 and
  uniquely determines Q = exp(nF(E° - E)/(RT)). Non-equilibrium polarized cells
  are not claimed.

  Theory Card (statement_zh): 对温度 T>0 下的可逆电化学电池，设 R>0、F>0、转移电子数
  n>0、反应商 Q>0，由 ΔrG = ΔrG° + RT·ln Q 与 ΔrG = -nFE 推出
  E = E° - (RT/nF)·ln Q。当 Q=1 时 E=E°；E 关于 Q>0 严格递减，且可唯一反解
  Q = exp(nF(E° - E)/(RT))。不声称非平衡极化体系。

  All cells use the kernel structures `PhysicalConstants` and
  `ElectrochemicalCell` of `ChemLean.Kernel`; no local cell type is introduced.
  Numerical values are chosen so that everything computes by `norm_num`:
  R = F = 1, T = 1, n = 2, E° = 3, Q = e (hence `ln Q = 1`), so the Nernst
  slope is `RT/(nF) = 1/2`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Mathlib.Tactic.NormNum

namespace Nernst.Examples

open ChemLean.Kernel

/-- 测试常数（中文）：所有常数取 $1$，于是 `R = NA·kB` 与 `F = NA·e` 成立。
Test constants (English): every constant equals $1$, so `R = NA·kB` and `F = NA·e`. -/
def testConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/--
测试电池（中文）：`T = 1`、`n = 2`、`E° = 3`、`Q = e`（故 `ln Q = 1`）。它满足 kernel
结构与卡片的全部正性假设。

Test cell (English): `T = 1`, `n = 2`, `E° = 3`, `Q = e` (so `ln Q = 1`). It satisfies
every positivity hypothesis of the kernel structure and of the card.
-/
noncomputable def testCell : ElectrochemicalCell where
  constants := testConstants
  T := 1
  T_pos := by norm_num
  n := 2
  n_ne_zero := by norm_num
  E_std := 3
  quotient := { Q := Real.exp 1, Q_pos := Real.exp_pos 1 }

theorem testCell_n_pos : 0 < testCell.n := by norm_num [testCell]

/-- 测试电池在 `Q = e` 处满足反应等温式：`-5 = -6 + R·T·ln Q`。
The test cell satisfies the reaction isotherm at `Q = e`: `-5 = -6 + R·T·ln Q`. -/
theorem testCell_isotherm :
    (-5 : ℝ) = (-6) + testCell.constants.R * testCell.T * Real.log testCell.quotient.Q := by
  rw [show testCell.quotient.Q = Real.exp 1 from rfl, Real.log_exp]
  norm_num [testCell, testConstants]

/-- 测试电池在 `Q = e` 处满足桥：`-5 = -n·F·(5/2)`。
The test cell satisfies the bridge at `Q = e`: `-5 = -n·F·(5/2)`. -/
theorem testCell_bridge : (-5 : ℝ) = testCell.deltaG (5 / 2 : ℝ) := by
  unfold ElectrochemicalCell.deltaG
  norm_num [testCell, testConstants]

/-- 测试电池的标准态桥：`-6 = -n·F·E°`。
The standard-state link of the test cell: `-6 = -n·F·E°`. -/
theorem testCell_standard : (-6 : ℝ) = testCell.deltaG testCell.E_std := by
  unfold ElectrochemicalCell.deltaG
  norm_num [testCell, testConstants]

/--
脱离标准态的电池（中文）：与测试电池相同，但标准电位取 `4`，与 `ΔrG° = -6` 不满足
`ΔrG° = -nF·E°`（因为 `-ΔrG°/(nF) = 3`）。用于说明主定理的 `h_standard` 是必需的。

Detached cell (English): the test cell with its standard potential replaced by `4`, so
that `ΔrG° = -nF·E°` fails for `ΔrG° = -6` (since `-ΔrG°/(nF) = 3`). It witnesses that
`h_standard` is a necessary hypothesis of the primary theorem.
-/
noncomputable def detachedCell : ElectrochemicalCell := { testCell with E_std := 4 }

theorem detachedCell_n_pos : 0 < detachedCell.n := testCell_n_pos

/-- 脱离标准态的电池仍满足反应等温式与桥（二者不涉及 `E°`）。
The detached cell still satisfies the reaction isotherm and the bridge (neither involves
`E°`). -/
theorem detachedCell_isotherm :
    (-5 : ℝ) = (-6) + detachedCell.constants.R * detachedCell.T *
      Real.log detachedCell.quotient.Q := testCell_isotherm

theorem detachedCell_bridge : (-5 : ℝ) = detachedCell.deltaG (5 / 2 : ℝ) := testCell_bridge

/--
负电子转移数的电池（中文）：与测试电池相同，但 `n = -2`。它的 Nernst 斜率为负，电位关于
`Q` 递增。用于说明卡片的 `n > 0` 对“严格递减”是必需的。

Negative-transfer cell (English): the test cell with `n = -2`. Its Nernst slope is
negative and its potential is increasing in `Q`. It witnesses that the card's `n > 0` is
necessary for "strictly decreasing".
-/
noncomputable def negativeCell : ElectrochemicalCell :=
  { testCell with n := -2, n_ne_zero := by norm_num }

end Nernst.Examples
