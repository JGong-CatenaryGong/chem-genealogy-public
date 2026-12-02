/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Root module of the formalization artifact / 形式化工件的根模块.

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

  Module layout / 模块布局:
  * `Definitions` — the two local definitions `Nernst.potential`
    (`E(Q) = E° - (RT/nF)·ln Q`) and `Nernst.quotientOf`
    (`Q(E) = exp(nF(E° - E)/(RT))`). The cell is the shared kernel structure
    `ChemLean.Kernel.ElectrochemicalCell`; the bridge `ΔrG = -nFE` is the kernel
    definition `ElectrochemicalCell.deltaG`.
  * `Proofs.Basic` — facts about the kernel bridge (bijective in the potential),
    the structure-free core `nernst_formula_of_isotherm_and_bridge`, its
    functional reading `nernst_formula_functional`, the slope sign, the inverse
    identities of `potential`/`quotientOf`, and
    `standard_bridge_of_unit_quotient`.
  * `Proofs.Examples` — the concrete witness cells (kernel structures only).
  * `Proofs` — proof hub re-exporting the two `Proofs.*` modules.
  * `Statements` — the card-level theorems: `nernst_equation` (primary),
    `nernst_equation_potential`, `standard_potential_of_unit_quotient`,
    `potential_strictAntiOn`, `quotient_eq_quotientOf`, `quotient_unique`, their
    auxiliary forms, and the concrete non-triviality witnesses.

  Scope notes / 范围说明: the statement follows the card. The card's positivity
  hypotheses are the kernel fields `T_pos`, `constants.R_pos`,
  `constants.F_pos`, `quotient.Q_pos` plus the explicit hypothesis
  `hn : 0 < cell.n` (the kernel only requires `n ≠ 0`). The card's two equations
  are the explicit hypotheses `h_isotherm` and `h_bridge`. Combining them yields
  a formula involving `E°` only through the standard-state link
  `ΔrG° = -nFE°`, which the card leaves implicit; it is kept as the explicit
  hypothesis `h_standard`, recorded in `report.json.premise_gaps`, and shown in
  `standard_bridge_of_unit_quotient` / `nernst_potential_of_reversible` to follow
  from the card's own premises at `Q = 1` under the functional reading. Nothing
  is claimed about non-equilibrium (polarized) cells: the kernel's
  `OverpotentialInterface` is not used and no kinetics is modelled.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel modules imported: `ChemLean.Kernel.Electrochem` only (it already
  provides `Thermo`, `Stoichiometry`, `Units`, `Dimensions` and the Mathlib
  log/exp lemmas); the umbrella `Mathlib` module is deliberately avoided. The
  artifact contains no placeholder proof and no custom foundational declaration.
-/
import Statements
