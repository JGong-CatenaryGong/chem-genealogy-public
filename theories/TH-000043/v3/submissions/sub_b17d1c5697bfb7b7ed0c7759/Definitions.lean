/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Definitions module / 定义模块: the two local definitions of the artifact.

  Theory Card (statement_zh): 对温度 T>0 下的可逆电化学电池，设 R>0、F>0、转移电子数
  n>0、反应商 Q>0，由 ΔrG = ΔrG° + RT·ln Q 与 ΔrG = -nFE 推出
  E = E° - (RT/nF)·ln Q。当 Q=1 时 E=E°；E 关于 Q>0 严格递减，且可唯一反解
  Q = exp(nF(E° - E)/(RT))。不声称非平衡极化体系。

  Theory Card (statement_en): For a reversible electrochemical cell at
  temperature T>0 with R>0, F>0, electron transfer number n>0, and positive
  reaction quotient Q>0, combining ΔrG = ΔrG° + RT·ln Q with ΔrG = -nFE yields
  E = E° - (RT/nF)·ln Q. At Q=1, E=E°; E is strictly decreasing in Q>0 and
  uniquely determines Q = exp(nF(E° - E)/(RT)). Non-equilibrium polarized cells
  are not claimed.

  The cell itself is NOT redefined locally: the shared kernel structure
  `ChemLean.Kernel.ElectrochemicalCell` carries the temperature `T` with
  `T_pos : 0 < T`, the electron transfer number `n` with `n_ne_zero`, the
  standard potential `E_std`, the reaction quotient `quotient` with
  `Q_pos : 0 < Q`, and the positive constants `R`, `F`. The bridge
  `ΔrG = -nFE` is the kernel definition `ElectrochemicalCell.deltaG`.

  Local definitions / 本地定义 (kernel-1.0.0 has no Nernst potential):
  * `Nernst.potential`   — the Nernst potential `E(Q) = E° - (RT/nF)·ln Q`;
  * `Nernst.quotientOf`  — the reaction quotient recovered from the potential,
                           `Q(E) = exp(nF(E° - E)/(RT))`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Electrochem

namespace Nernst

open ChemLean.Kernel

/--
Nernst 电位函数（中文）：可逆电池在反应商 `Q` 处的电位
`E(Q) = E° - (RT/nF)·ln Q`，其中 `E° = cell.E_std`，`R`、`F` 取自 `cell.constants`，
`T = cell.T`，`n = cell.n`。当 `0 < n` 时它关于 `Q > 0` 严格递减（见 `Statements.lean`）。

Nernst potential (English): the potential `E(Q) = E° - (RT/nF)·ln Q` of a reversible
cell at reaction quotient `Q`, with `E° = cell.E_std`, `R`, `F` taken from
`cell.constants`, `T = cell.T` and `n = cell.n`. For `0 < n` it is strictly decreasing
in `Q > 0` (see `Statements.lean`).
-/
noncomputable def potential (cell : ElectrochemicalCell) (Q : ℝ) : ℝ :=
  cell.E_std - cell.constants.R * cell.T / (cell.n * cell.constants.F) * Real.log Q

/--
反解的反应商（中文）：由 Nernst 电位 `E` 反解出的反应商
`Q(E) = exp(nF(E° - E)/(RT))`。它是 `potential` 在 `Q > 0` 上的逆映射
（见 `Proofs/Basic.lean` 中的 `potential_quotientOf` 与 `quotientOf_potential`）。

Reaction quotient recovered from the potential (English): the quotient
`Q(E) = exp(nF(E° - E)/(RT))` obtained by inverting the Nernst potential. It is the
inverse of `potential` on `Q > 0` (see `potential_quotientOf` and `quotientOf_potential`
in `Proofs/Basic.lean`).
-/
noncomputable def quotientOf (cell : ElectrochemicalCell) (E : ℝ) : ℝ :=
  Real.exp (cell.n * cell.constants.F * (cell.E_std - E) / (cell.constants.R * cell.T))

end Nernst
