/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Statements module / 陈述模块: the card-level theorems and the concrete
  non-triviality witnesses.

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

  How the card's symbols map / 卡片符号到 Lean 的映射:
  * reversible cell → the kernel structure `ChemLean.Kernel.ElectrochemicalCell`
    (`T`, `T_pos`, `n`, `n_ne_zero`, `E_std`, `quotient`, `constants`);
  * `T > 0` → `cell.T_pos`; `R > 0` → `cell.constants.R_pos`;
    `F > 0` → `cell.constants.F_pos`; `Q > 0` → `cell.quotient.Q_pos`;
  * `n > 0` → explicit hypothesis `hn : 0 < cell.n` (the kernel only requires `n ≠ 0`);
  * `ΔrG = ΔrG° + RT·ln Q` → `h_isotherm`;
  * `ΔrG = -nFE` → `h_bridge : ΔG = cell.deltaG E` (kernel bridge);
  * `E°` → `cell.E_std`; `Q` → `cell.quotient.Q`;
  * `ΔrG° = -nFE°` → `h_standard` (the card leaves this implicit; see
    `report.json.premise_gaps` and `standard_bridge_of_unit_quotient`).

  Card-level statements / 卡片级陈述:
  * `nernst_equation` (primary / 主定理) — "combining ... yields
    E = E° - (RT/nF)·ln Q";
  * `nernst_equation_potential` — the same through the Nernst potential function;
  * `standard_potential_of_unit_quotient` — "At Q=1, E=E°";
  * `potential_strictAntiOn` — "E is strictly decreasing in Q>0";
  * `quotient_eq_quotientOf` — "uniquely determines Q = exp(nF(E°-E)/(RT))";
  * `quotient_unique` — any positive quotient with the same potential equals `Q`.

  No new physical premise is introduced beyond `h_standard`, which is declared.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace Nernst

open ChemLean.Kernel

/-! ### The Nernst equation -/

/--
**Nernst 方程（主定理，中文）**：设 `cell` 是可逆电化学电池——温度 `T = cell.T > 0`、
`R = cell.constants.R > 0`、`F = cell.constants.F > 0`、转移电子数 `n = cell.n > 0`、
反应商 `Q = cell.quotient.Q > 0`——并设 `ΔGStd`（即 `ΔrG°`）、`ΔG`（即 `ΔrG`）、`E`
满足反应等温式 `ΔG = ΔGStd + R·T·ln Q`（`h_isotherm`）、桥 `ΔG = -n·F·E`（`h_bridge`，
即 kernel 的 `ElectrochemicalCell.deltaG`）以及标准态桥 `ΔGStd = -n·F·E°`（`h_standard`，
`E° = cell.E_std`）。则 `E = E° - (RT/nF)·ln Q`。

`h_standard` 是卡片未明说的前提：它正是卡片的桥 `ΔrG = -nFE` 在标准态 `Q = 1` 处的取值
（见 `report.json.premise_gaps` 与 `standard_bridge_of_unit_quotient`）。证明不是定义
展开：它把两条方程合并后用 `nF ≠ 0` 消去 `nF`（见 `nernst_formula_of_isotherm_and_bridge`）。

**Nernst equation (primary theorem, English)**: let `cell` be a reversible
electrochemical cell — temperature `T = cell.T > 0`, `R = cell.constants.R > 0`,
`F = cell.constants.F > 0`, electron transfer number `n = cell.n > 0`, reaction quotient
`Q = cell.quotient.Q > 0` — and let `ΔGStd` (i.e. `ΔrG°`), `ΔG` (i.e. `ΔrG`), `E` satisfy
the reaction isotherm `ΔG = ΔGStd + R·T·ln Q` (`h_isotherm`), the bridge `ΔG = -n·F·E`
(`h_bridge`, the kernel's `ElectrochemicalCell.deltaG`) and the standard-state bridge
`ΔGStd = -n·F·E°` (`h_standard`, with `E° = cell.E_std`). Then `E = E° - (RT/nF)·ln Q`.

`h_standard` is the premise the card leaves implicit: it is the card's own bridge
`ΔrG = -nFE` evaluated at the standard state `Q = 1` (see `report.json.premise_gaps` and
`standard_bridge_of_unit_quotient`). The proof is not a definitional unfolding: the two
equations are combined and `nF` is cancelled using `nF ≠ 0`
(see `nernst_formula_of_isotherm_and_bridge`).
-/
theorem nernst_equation (cell : ElectrochemicalCell) (hn : 0 < cell.n) (ΔGStd ΔG E : ℝ)
    (h_isotherm : ΔG = ΔGStd + cell.constants.R * cell.T * Real.log cell.quotient.Q)
    (h_bridge : ΔG = cell.deltaG E)
    (h_standard : ΔGStd = cell.deltaG cell.E_std) :
    E = cell.E_std - cell.constants.R * cell.T / (cell.n * cell.constants.F) *
      Real.log cell.quotient.Q := by
  unfold ElectrochemicalCell.deltaG at h_bridge h_standard
  exact nernst_formula_of_isotherm_and_bridge (mul_ne_zero (ne_of_gt hn) cell.constants.F_ne_zero)
    h_isotherm h_bridge h_standard

/--
Nernst 方程的函数形式（中文）：与 `nernst_equation` 相同的假设下，电位 `E` 等于电池在
自身反应商处的 Nernst 电位函数值 `potential cell Q`。

Functional form of the Nernst equation (English): under the hypotheses of
`nernst_equation`, the potential `E` equals the Nernst potential function
`potential cell Q` of the cell at its own reaction quotient.
-/
theorem nernst_equation_potential (cell : ElectrochemicalCell) (hn : 0 < cell.n)
    (ΔGStd ΔG E : ℝ)
    (h_isotherm : ΔG = ΔGStd + cell.constants.R * cell.T * Real.log cell.quotient.Q)
    (h_bridge : ΔG = cell.deltaG E)
    (h_standard : ΔGStd = cell.deltaG cell.E_std) :
    E = potential cell cell.quotient.Q :=
  nernst_equation cell hn ΔGStd ΔG E h_isotherm h_bridge h_standard

/--
`Q = 1` 时 `E = E°`（中文）：在与主定理相同的假设下，若电池的反应商为 `1`，则电位等于
标准电位 `cell.E_std`。

"At `Q = 1`, `E = E°`" (English): under the hypotheses of the primary theorem, if the
reaction quotient of the cell is `1`, the potential equals the standard potential
`cell.E_std`.
-/
theorem standard_potential_of_unit_quotient (cell : ElectrochemicalCell) (hn : 0 < cell.n)
    (ΔGStd ΔG E : ℝ) (hQ : cell.quotient.Q = 1)
    (h_isotherm : ΔG = ΔGStd + cell.constants.R * cell.T * Real.log cell.quotient.Q)
    (h_bridge : ΔG = cell.deltaG E)
    (h_standard : ΔGStd = cell.deltaG cell.E_std) : E = cell.E_std := by
  have h := nernst_equation cell hn ΔGStd ΔG E h_isotherm h_bridge h_standard
  rw [hQ, Real.log_one, mul_zero, sub_zero] at h
  exact h

/--
函数读法下的主定理（中文）：若卡片的两条方程对一切 `Q > 0` 成立（`ΔG`、`E` 是 `Q` 的
函数），且 `cell.E_std` 是单位反应商处的电位，则对一切 `Q > 0` 有 `E Q = potential cell Q`。
这里不再需要 `h_standard`：它由 `standard_bridge_of_unit_quotient` 从卡片自身前提导出。

Primary theorem under the functional reading (English): if the two card equations hold at
every `Q > 0` (`ΔG`, `E` functions of `Q`) and `cell.E_std` is the potential at unit
reaction quotient, then `E Q = potential cell Q` for every `Q > 0`. `h_standard` is no
longer needed: it follows from the card's own premises by
`standard_bridge_of_unit_quotient`.
-/
theorem nernst_potential_of_reversible (cell : ElectrochemicalCell) (hn : 0 < cell.n)
    (ΔGStd : ℝ) (ΔG E : ℝ → ℝ)
    (h_isotherm : ∀ Q, 0 < Q → ΔG Q = ΔGStd + cell.constants.R * cell.T * Real.log Q)
    (h_bridge : ∀ Q, 0 < Q → ΔG Q = cell.deltaG (E Q))
    (hE : cell.E_std = E 1) :
    ∀ Q, 0 < Q → E Q = potential cell Q := by
  intro Q hQ
  have hstd := standard_bridge_of_unit_quotient cell ΔGStd ΔG E h_isotherm h_bridge hE
  unfold ElectrochemicalCell.deltaG at hstd
  rw [potential_def]
  exact nernst_formula_of_isotherm_and_bridge (mul_ne_zero (ne_of_gt hn) cell.constants.F_ne_zero)
    (h_isotherm Q hQ) (h_bridge Q hQ) hstd

/-! ### Monotonicity in the reaction quotient -/

/--
`E` 关于 `Q > 0` 严格递减（中文）：当 `0 < n` 时，Nernst 电位函数 `potential cell` 在
`Set.Ioi 0` 上严格反单调：对 `0 < Q₁ < Q₂` 有 `potential cell Q₂ < potential cell Q₁`。
证明用到 `RT/(nF) > 0` 与 `Real.log` 在正实数上的严格单调性。

`E` is strictly decreasing in `Q > 0` (English): for `0 < n` the Nernst potential
function `potential cell` is strictly antitone on `Set.Ioi 0`: for `0 < Q₁ < Q₂`,
`potential cell Q₂ < potential cell Q₁`. The proof uses `RT/(nF) > 0` and the strict
monotonicity of `Real.log` on the positive reals.
-/
theorem potential_strictAntiOn (cell : ElectrochemicalCell) (hn : 0 < cell.n) :
    StrictAntiOn (potential cell) (Set.Ioi 0) := by
  have hs := slope_pos cell hn
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  have hlog : Real.log Q₁ < Real.log Q₂ := Real.strictMonoOn_log hQ₁ hQ₂ hlt
  have := mul_lt_mul_of_pos_left hlog hs
  unfold potential
  linarith

/--
逐点形式（中文）：对 `0 < Q₁`、`0 < Q₂`，`potential cell Q₂ < potential cell Q₁` 当且仅当
`Q₁ < Q₂`。反向由严格递减直接给出；正向说明电位相同意味着反应商相同。

Pointwise form (English): for `0 < Q₁`, `0 < Q₂`, `potential cell Q₂ < potential cell Q₁`
iff `Q₁ < Q₂`. The backward direction is strict decrease; the forward direction shows that
equal potentials force equal quotients.
-/
theorem potential_lt_potential_iff (cell : ElectrochemicalCell) (hn : 0 < cell.n)
    {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) :
    potential cell Q₂ < potential cell Q₁ ↔ Q₁ < Q₂ := by
  constructor
  · intro h
    rcases lt_trichotomy Q₁ Q₂ with hlt | heq | hgt
    · exact hlt
    · subst heq; exact absurd h (lt_irrefl _)
    · have := potential_strictAntiOn cell hn hQ₂ hQ₁ hgt
      linarith
  · intro hlt
    exact potential_strictAntiOn cell hn hQ₁ hQ₂ hlt

/--
`E = E°` 当且仅当 `Q = 1`（中文）：对 `Q > 0`，Nernst 电位等于标准电位当且仅当反应商为
`1`。`←` 是卡片所说的“At `Q = 1`, `E = E°`”；`→` 是严格递减的推论。

`E = E°` iff `Q = 1` (English): for `Q > 0`, the Nernst potential equals the standard
potential iff the quotient is `1`. The `←` direction is the card's "At `Q = 1`, `E = E°`";
the `→` direction is a consequence of strict decrease.
-/
theorem potential_eq_standard_iff (cell : ElectrochemicalCell) (hn : 0 < cell.n) {Q : ℝ}
    (hQ : 0 < Q) : potential cell Q = cell.E_std ↔ Q = 1 := by
  constructor
  · intro h
    rw [← potential_one cell] at h
    rcases lt_trichotomy Q 1 with hlt | heq | hgt
    · have := (potential_lt_potential_iff cell hn hQ (by norm_num : (0 : ℝ) < 1)).mpr hlt
      linarith
    · exact heq
    · have := (potential_lt_potential_iff cell hn (by norm_num : (0 : ℝ) < 1) hQ).mpr hgt
      linarith
  · rintro rfl
    exact potential_one cell

/--
`n < 0` 时电位递增（中文）：当 `cell.n < 0` 时，Nernst 电位函数在 `Q > 0` 上严格单调。
这说明卡片的 `n > 0` 对“严格递减”是必需的（见 `Examples.strictDecrease_needs_positive_n`）。

For `n < 0` the potential is increasing (English): when `cell.n < 0`, the Nernst potential
function is strictly monotone on `Q > 0`. Hence the card's `n > 0` is necessary for
"strictly decreasing" (see `Examples.strictDecrease_needs_positive_n`).
-/
theorem potential_strictMonoOn_of_neg (cell : ElectrochemicalCell) (hn : cell.n < 0) :
    StrictMonoOn (potential cell) (Set.Ioi 0) := by
  have hs := slope_neg_of_neg cell hn
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  have hlog : Real.log Q₁ < Real.log Q₂ := Real.strictMonoOn_log hQ₁ hQ₂ hlt
  have := mul_lt_mul_of_neg_left hlog hs
  unfold potential
  linarith

/-! ### The Nernst potential uniquely determines the reaction quotient -/

/--
反解（中文）：在与主定理相同的假设下，电池的反应商由电位唯一确定：
`Q = exp(nF(E° - E)/(RT))`，即 `cell.quotient.Q = quotientOf cell E`。

Inversion (English): under the hypotheses of the primary theorem, the reaction quotient of
the cell is determined by the potential: `Q = exp(nF(E° - E)/(RT))`, i.e.
`cell.quotient.Q = quotientOf cell E`.
-/
theorem quotient_eq_quotientOf (cell : ElectrochemicalCell) (hn : 0 < cell.n)
    (ΔGStd ΔG E : ℝ)
    (h_isotherm : ΔG = ΔGStd + cell.constants.R * cell.T * Real.log cell.quotient.Q)
    (h_bridge : ΔG = cell.deltaG E)
    (h_standard : ΔGStd = cell.deltaG cell.E_std) :
    cell.quotient.Q = quotientOf cell E := by
  have h := nernst_equation_potential cell hn ΔGStd ΔG E h_isotherm h_bridge h_standard
  rw [h]
  exact (quotientOf_potential cell cell.quotient.Q_pos).symm

/--
唯一性（中文）：在与主定理相同的假设下，任何给出同一电位 `E` 的正反应商 `Q'` 都等于电池
自身的反应商：`E = potential cell Q'` 且 `0 < Q'` 蕴含 `Q' = cell.quotient.Q`。

Uniqueness (English): under the hypotheses of the primary theorem, every positive quotient
`Q'` that yields the same potential `E` equals the cell's own quotient: `0 < Q'` and
`E = potential cell Q'` imply `Q' = cell.quotient.Q`.
-/
theorem quotient_unique (cell : ElectrochemicalCell) (hn : 0 < cell.n)
    (ΔGStd ΔG E : ℝ)
    (h_isotherm : ΔG = ΔGStd + cell.constants.R * cell.T * Real.log cell.quotient.Q)
    (h_bridge : ΔG = cell.deltaG E)
    (h_standard : ΔGStd = cell.deltaG cell.E_std)
    {Q' : ℝ} (hQ' : 0 < Q') (h' : E = potential cell Q') : Q' = cell.quotient.Q := by
  have h := quotient_eq_quotientOf cell hn ΔGStd ΔG E h_isotherm h_bridge h_standard
  rw [h, h']
  exact (quotientOf_potential cell hQ').symm

/-! ### Concrete non-triviality witnesses -/

namespace Examples

/--
非空洞性（中文）：测试电池满足主定理的全部假设（`testCell_isotherm`、`testCell_bridge`、
`testCell_standard`、`testCell_n_pos`），其 Nernst 电位为 `5/2`。

Non-vacuity (English): the test cell satisfies every hypothesis of the primary theorem
(`testCell_isotherm`, `testCell_bridge`, `testCell_standard`, `testCell_n_pos`), and its
Nernst potential is `5/2`.
-/
theorem testCell_potential : potential testCell testCell.quotient.Q = 5 / 2 :=
  (nernst_equation_potential testCell testCell_n_pos (-6) (-5) (5 / 2 : ℝ)
    testCell_isotherm testCell_bridge testCell_standard).symm

/--
电位不恒等于标准电位（中文）：在上述实例中 `E = 5/2 ≠ 3 = E°`，即 Nernst 修正项不为零，
主定理的结论不是 `E° = E°` 型的重言式。

The potential is not identically the standard potential (English): in the instance above
`E = 5/2 ≠ 3 = E°`, so the Nernst correction is nonzero and the conclusion of the primary
theorem is not a tautology of the form `E° = E°`.
-/
theorem testCell_potential_ne_standard :
    potential testCell testCell.quotient.Q ≠ testCell.E_std := by
  rw [testCell_potential]
  norm_num [testCell]

/--
反解公式的具体检验（中文）：由电位 `5/2` 反解得到 `quotientOf testCell (5/2) = e`，
正是测试电池的反应商。

Concrete check of the inversion formula (English): inverting the potential `5/2` gives
`quotientOf testCell (5/2) = e`, the reaction quotient of the test cell.
-/
theorem testCell_quotientOf : quotientOf testCell (5 / 2 : ℝ) = testCell.quotient.Q := by
  rw [← testCell_potential]
  exact quotientOf_potential testCell testCell.quotient.Q_pos

/--
脱离标准态电池的电位（中文）：`potential detachedCell Q = 4 - 1/2 = 7/2`。

Potential of the detached cell (English): `potential detachedCell Q = 4 - 1/2 = 7/2`.
-/
theorem detachedCell_potential : potential detachedCell detachedCell.quotient.Q = 7 / 2 := by
  unfold Nernst.potential
  rw [show detachedCell.quotient.Q = Real.exp 1 from rfl, Real.log_exp]
  norm_num [detachedCell, testCell, testConstants]

/--
假设 `h_standard` 是必需的（中文）：去掉标准态桥后，主定理不成立。`detachedCell` 满足
`0 < n`、反应等温式与桥（`detachedCell_isotherm`、`detachedCell_bridge`），但
`E = 5/2 ≠ 7/2 = potential detachedCell Q`。这说明卡片未明说的 `ΔrG° = -nFE°` 不是
可由其余前提推出的结论，而是推导的真实前提。

The hypothesis `h_standard` is necessary (English): without the standard-state link the
primary theorem fails. `detachedCell` satisfies `0 < n`, the reaction isotherm and the
bridge (`detachedCell_isotherm`, `detachedCell_bridge`), yet
`E = 5/2 ≠ 7/2 = potential detachedCell Q`. Hence the implicit `ΔrG° = -nFE°` of the card
is not derivable from the other premises but is a genuine premise of the derivation.
-/
theorem nernst_fails_without_standard_bridge :
    ¬ (∀ (c : ElectrochemicalCell), 0 < c.n → ∀ (ΔGStd ΔG E : ℝ),
        ΔG = ΔGStd + c.constants.R * c.T * Real.log c.quotient.Q →
        ΔG = c.deltaG E → E = potential c c.quotient.Q) := by
  intro h
  have hres := h detachedCell detachedCell_n_pos (-6) (-5) (5 / 2 : ℝ)
    detachedCell_isotherm detachedCell_bridge
  rw [detachedCell_potential] at hres
  norm_num at hres

theorem negativeCell_potential_one : potential negativeCell 1 = 3 := by
  unfold Nernst.potential
  rw [Real.log_one]
  norm_num [negativeCell, testCell, testConstants]

theorem negativeCell_potential_e : potential negativeCell (Real.exp 1) = 7 / 2 := by
  unfold Nernst.potential
  rw [Real.log_exp]
  norm_num [negativeCell, testCell, testConstants]

/--
卡片的 `n > 0` 对“严格递减”是必需的（中文）：`negativeCell`（`n = -2`）在 `Q = 1` 处电位为
`3`，在 `Q = e > 1` 处电位为 `7/2 > 3`，故其电位函数在 `Q > 0` 上不是严格递减的。

The card's `n > 0` is necessary for "strictly decreasing" (English): `negativeCell`
(`n = -2`) has potential `3` at `Q = 1` and `7/2 > 3` at `Q = e > 1`, so its potential
function is not strictly decreasing on `Q > 0`.
-/
theorem strictDecrease_needs_positive_n :
    ¬ StrictAntiOn (potential negativeCell) (Set.Ioi 0) := by
  intro h
  have hlt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hres := h (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (Real.exp_pos 1)) hlt
  rw [negativeCell_potential_e, negativeCell_potential_one] at hres
  norm_num at hres

end Examples

end Nernst
