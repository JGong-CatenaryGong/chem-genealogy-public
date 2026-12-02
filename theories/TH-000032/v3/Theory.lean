/-
  Theory TH-000032 — Kasha Rule (Kasha 规则)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh): 对具有非负辐射率 rad_n 与内转换率 ic_n 的能级体系，
  若 1≤n≤N 时总衰变率 rad_n+ic_n 均为正，则把高能级发射产额定义为最低发射能级
  以上各能级发射贡献之和。Kasha 行为成立当且仅当所有高能级辐射率为零，等价地
  upperYield=0。该陈述是在所述正性假设下的能级动力学刻画，不解释快速内转换的
  微观起源，也不普遍适用于所有分子。

  Theory Card (statement_en): For a level system with nonnegative radiative
  rates rad_n and internal-conversion rates ic_n, and positive total decay
  rad_n+ic_n for 1≤n≤N, define the upper-level emission yield as the sum of
  emission contributions from levels above the lowest emitting level. Kasha
  behavior holds if and only if every upper-level radiative rate is zero;
  equivalently upperYield=0. The statement is a level-kinetics characterization
  under the stated positivity assumptions; it does not explain the microscopic
  origin of fast internal conversion or apply universally to all molecules.

  Module layout / 模块布局:
  * `Definitions` — the level system `LevelSystem N` (radiative and
    internal-conversion rates per level with the card's nonnegativity and
    positivity hypotheses as explicit fields), `totalDecay`, the emission
    contribution `emissionContribution = rad/(rad+ic)`, the upper levels
    `upperLevels s = {n | s < n}`, the upper-level emission yield `upperYield`,
    the lowest emitting level `IsLowestEmitting`, and Kasha behavior
    `KashaBehavior` (luminescence only from `s`);
  * `Proofs.Basic` — the structure-free core `yieldsSum_eq_zero_iff`, the
    lemmas on decay rates, emission contributions and upper-level yields, the
    criterion relative to an arbitrary reference level, and existence and
    uniqueness of the lowest emitting level;
  * `Proofs` — the proof hub re-exporting `Proofs.Basic`;
  * `Statements` — the card-level primary theorem `upperYield_eq_zero_iff`
    (the upper-level emission yield vanishes iff every level above the lowest
    emitting level has zero radiative rate), its equivalent forms
    `kasha_criterion` and `kashaBehavior_iff_upperYield_eq_zero` in terms of
    Kasha behavior, and the concrete non-triviality witnesses of
    `Kasha.Examples`.

  Scope notes / 范围说明: the statement follows the card exactly. The card's
  three hypotheses (nonnegative radiative rates, nonnegative internal-conversion
  rates, positive total decay) are explicit fields of `LevelSystem`; the
  unwrapped theorem `yieldsSum_eq_zero_iff` shows that every hypothesis used in
  the proof is an explicit argument. The card does not spell out the emission
  contribution, the lowest emitting level, or Kasha behavior; the artifact fixes
  the standard readings (intrinsic level quantum yield; emitting level with no
  lower emitting level, unique when it exists; luminescence only from the lowest
  emitting level, as in the IUPAC Gold Book wording cited by the card) and
  records them in `report.json.premise_gaps`. No time-dependent population
  kinetics (cascade feeding, excitation conditions), no microscopic model of
  internal conversion, and no energy ladder is modelled; these scope choices are
  recorded in `report.json`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No shared kernel module defines a level system carrying decay rates (the
  kernel's `SpectralModel` is a bare energy ladder without rates), so only
  minimal Mathlib modules are imported; the umbrella `Mathlib` module is
  deliberately avoided. The artifact contains no placeholder proof and no
  custom foundational declaration, and no declaration outside the kernel's
  safety discipline.
-/
import Statements
