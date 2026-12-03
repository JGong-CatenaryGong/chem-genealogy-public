/-
  ChemRelation — right interface copy / 右端接口副本.

  Source / 来源:
    theory_no   : TH-000043 (version 3)
    theory      : Nernst Equation (Nernst 方程)
    submission  : sub_b17d1c5697bfb7b7ed0c7759
    repo commit : 60950bedacb6d06b6e921447c2149b385904b980
    repo path   : theories/TH-000043/v3/submissions/sub_b17d1c5697bfb7b7ed0c7759
    primary     : `Nernst.nernst_equation`

  The declarations below are copied verbatim from the accepted artifact's
  `Definitions.lean`, `Proofs/Basic.lean`, `Proofs/Examples.lean` and
  `Statements.lean`. Both accepted artifacts declare the module name `Theory`,
  so they cannot be imported together; relation discipline v2 section 3 permits
  this source-annotated copy. Only the local `import` lines are adjusted for the
  single-file layout; no declaration name, signature, statement or proof text
  is changed. The order preserves the accepted import graph
  `Definitions → Proofs/Basic → Proofs/Examples → Statements`.
-/
import ChemLean.Kernel.Electrochem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! ## Copied verbatim from `right_src/Definitions.lean` -/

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


/-! ## Copied verbatim from `right_src/Proofs/Basic.lean` -/

/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Proofs/Basic: auxiliary lemmas shared by the card-level theorems.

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

  Naming of the card's symbols / 卡片符号的命名:
  `ΔG` = ΔrG, `ΔGStd` = ΔrG°, `EStd` = E°, `R`, `T`, `n`, `F`, `Q`, `E`.

  Contents / 内容:
  * facts about the kernel bridge `ElectrochemicalCell.deltaG` (it is bijective
    in the potential, with inverse `E = -ΔrG/(nF)`);
  * the structure-free core `nernst_formula_of_isotherm_and_bridge`: the pure
    algebra of "combining" the two card equations;
  * its functional reading `nernst_formula_functional` (the card equations at
    every `Q > 0`);
  * the slope sign, the inverse identities of `potential` and `quotientOf`;
  * `standard_bridge_of_unit_quotient`: under the functional reading the
    standard-state link `ΔrG° = -nFE°` follows from the card's own premises at
    `Q = 1`.

  No new physical premise is introduced here.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace Nernst

open ChemLean.Kernel

noncomputable section

/-! ### The kernel bridge `ΔrG = -nFE` -/

theorem nF_ne_zero (cell : ElectrochemicalCell) : cell.n * cell.constants.F ≠ 0 :=
  mul_ne_zero cell.n_ne_zero cell.constants.F_ne_zero

theorem T_ne_zero (cell : ElectrochemicalCell) : cell.T ≠ 0 := ne_of_gt cell.T_pos

theorem RT_pos (cell : ElectrochemicalCell) : 0 < cell.constants.R * cell.T :=
  mul_pos cell.constants.R_pos cell.T_pos

theorem RT_ne_zero (cell : ElectrochemicalCell) : cell.constants.R * cell.T ≠ 0 :=
  ne_of_gt (RT_pos cell)

theorem nF_pos (cell : ElectrochemicalCell) (hn : 0 < cell.n) :
    0 < cell.n * cell.constants.F :=
  mul_pos hn cell.constants.F_pos

/--
kernel 桥关于电位是单射（中文）：固定 `n ≠ 0`、`F ≠ 0` 时，同一反应 Gibbs 能只对应一个
电位，即 `cell.deltaG E₁ = cell.deltaG E₂ → E₁ = E₂`。

The kernel bridge is injective in the potential (English): for fixed `n ≠ 0`,
`F ≠ 0` a reaction Gibbs energy determines at most one potential.
-/
theorem deltaG_injective (cell : ElectrochemicalCell) : Function.Injective cell.deltaG := by
  intro E₁ E₂ h
  unfold ElectrochemicalCell.deltaG at h
  exact mul_left_cancel₀ (nF_ne_zero cell) (neg_inj.mp h)

/--
kernel 桥的逆（中文）：反应 Gibbs 能 `ΔG` 由电位 `E = -ΔG/(nF)` 实现，
`cell.deltaG (-ΔG/(nF)) = ΔG`。

Inverse of the kernel bridge (English): the potential `E = -ΔG/(nF)` realizes `ΔG`.
-/
theorem deltaG_neg_div (cell : ElectrochemicalCell) (ΔG : ℝ) :
    cell.deltaG (-ΔG / (cell.n * cell.constants.F)) = ΔG := by
  unfold ElectrochemicalCell.deltaG
  have hne := nF_ne_zero cell
  rw [neg_div, mul_neg, neg_neg, ← mul_div_assoc, mul_div_cancel_left₀ ΔG hne]

theorem deltaG_surjective (cell : ElectrochemicalCell) : Function.Surjective cell.deltaG :=
  fun ΔG => ⟨_, deltaG_neg_div cell ΔG⟩

/--
kernel 桥是双射（中文）：`deltaG` 在电位与反应 Gibbs 能之间是一一对应。

The kernel bridge is bijective (English): `deltaG` is a one-to-one correspondence
between potentials and reaction Gibbs energies.
-/
theorem deltaG_bijective (cell : ElectrochemicalCell) : Function.Bijective cell.deltaG :=
  ⟨deltaG_injective cell, deltaG_surjective cell⟩

theorem exists_deltaG (cell : ElectrochemicalCell) (ΔG : ℝ) : ∃ E, cell.deltaG E = ΔG :=
  ⟨_, deltaG_neg_div cell ΔG⟩

theorem eq_of_deltaG_eq (cell : ElectrochemicalCell) {E₁ E₂ : ℝ}
    (h : cell.deltaG E₁ = cell.deltaG E₂) : E₁ = E₂ :=
  deltaG_injective cell h

/-! ### Structure-free core: combining the two card equations -/

/--
无结构的核心形式（中文）：设 `nF ≠ 0`，把反应等温式 `ΔG = ΔGStd + RT·ln Q`、桥
`ΔG = -(nF·E)` 与标准态桥 `ΔGStd = -(nF·EStd)` 合并，即得 `E = EStd - (RT/nF)·ln Q`。
这是卡片“由……推出”的纯代数内容；它不需要 `n > 0`。

Structure-free core (English): for `nF ≠ 0`, combining the reaction isotherm
`ΔG = ΔGStd + RT·ln Q`, the bridge `ΔG = -(nF·E)` and the standard-state bridge
`ΔGStd = -(nF·EStd)` gives `E = EStd - (RT/nF)·ln Q`. This is the pure algebra of the
card's "combining ... yields"; it does not need `n > 0`.
-/
theorem nernst_formula_of_isotherm_and_bridge {R T n F Q EStd ΔGStd ΔG E : ℝ}
    (hnF : n * F ≠ 0)
    (h_isotherm : ΔG = ΔGStd + R * T * Real.log Q)
    (h_bridge : ΔG = -(n * F * E))
    (h_standard : ΔGStd = -(n * F * EStd)) :
    E = EStd - R * T / (n * F) * Real.log Q := by
  have hc : n * F * (R * T / (n * F) * Real.log Q) = R * T * Real.log Q := by
    rw [← mul_assoc, mul_comm (n * F) (R * T / (n * F)), div_mul_cancel₀ (R * T) hnF]
  have h2 : n * F * (EStd - R * T / (n * F) * Real.log Q)
      = n * F * EStd - R * T * Real.log Q := by
    rw [mul_sub, hc]
  have h1 : n * F * E = n * F * (EStd - R * T / (n * F) * Real.log Q) := by
    rw [h2]; linarith
  exact mul_left_cancel₀ hnF h1

/--
函数读法下的 Nernst 方程（中文）：若卡片的两条方程对一切 `Q > 0` 成立——反应 Gibbs 能
`ΔG` 与电位 `E` 都是 `Q` 的函数——则以单位反应商处的电位 `E 1` 为标准电位，对一切
`Q > 0` 有 `E Q = E 1 - (RT/nF)·ln Q`。这里不引入任何额外前提：标准态桥由 `Q = 1` 处
的两条卡片方程自动给出。

Nernst equation under the functional reading (English): if the two card equations
hold at every `Q > 0` — the reaction Gibbs energy `ΔG` and the potential `E` are functions
of `Q` — then, taking the potential `E 1` at unit reaction quotient as the standard
potential, `E Q = E 1 - (RT/nF)·ln Q` for every `Q > 0`. No extra premise is introduced:
the standard-state link follows from the two card equations at `Q = 1`.
-/
theorem nernst_formula_functional {R T n F ΔGStd : ℝ} (hnF : n * F ≠ 0) (ΔG E : ℝ → ℝ)
    (h_isotherm : ∀ Q, 0 < Q → ΔG Q = ΔGStd + R * T * Real.log Q)
    (h_bridge : ∀ Q, 0 < Q → ΔG Q = -(n * F * E Q)) :
    ∀ Q, 0 < Q → E Q = E 1 - R * T / (n * F) * Real.log Q := by
  intro Q hQ
  have h1 := h_bridge 1 (by norm_num)
  have h2 := h_isotherm 1 (by norm_num)
  rw [Real.log_one, mul_zero, add_zero] at h2
  rw [h2] at h1
  exact nernst_formula_of_isotherm_and_bridge hnF (h_isotherm Q hQ) (h_bridge Q hQ) h1

/-! ### The Nernst potential and its inverse -/

theorem potential_def (cell : ElectrochemicalCell) (Q : ℝ) :
    potential cell Q =
      cell.E_std - cell.constants.R * cell.T / (cell.n * cell.constants.F) * Real.log Q :=
  rfl

/--
Nernst 斜率为正（中文）：当 `0 < n` 时 `RT/(nF) > 0`。

The Nernst slope is positive (English): `RT/(nF) > 0` when `0 < n`.
-/
theorem slope_pos (cell : ElectrochemicalCell) (hn : 0 < cell.n) :
    0 < cell.constants.R * cell.T / (cell.n * cell.constants.F) :=
  div_pos (RT_pos cell) (nF_pos cell hn)

/--
`Q = 1` 处的电位（中文）：`potential cell 1 = cell.E_std`。

The potential at `Q = 1` (English): `potential cell 1 = cell.E_std`.
-/
theorem potential_one (cell : ElectrochemicalCell) : potential cell 1 = cell.E_std := by
  unfold potential
  simp

/--
反解公式是右逆（中文）：对任意电位 `E`，`potential cell (quotientOf cell E) = E`。

The inversion formula is a right inverse (English):
`potential cell (quotientOf cell E) = E` for every potential `E`.
-/
theorem potential_quotientOf (cell : ElectrochemicalCell) (E : ℝ) :
    potential cell (quotientOf cell E) = E := by
  unfold potential quotientOf
  rw [Real.log_exp]
  have h1 := cell.n_ne_zero
  have h2 := cell.constants.F_ne_zero
  have h3 := cell.constants.R_ne_zero
  have h4 := T_ne_zero cell
  field_simp; ring

theorem quotientOf_pos (cell : ElectrochemicalCell) (E : ℝ) : 0 < quotientOf cell E :=
  Real.exp_pos _

/--
反解公式是左逆（中文）：对 `Q > 0`，`quotientOf cell (potential cell Q) = Q`。

The inversion formula is a left inverse (English):
`quotientOf cell (potential cell Q) = Q` for `Q > 0`.
-/
theorem quotientOf_potential (cell : ElectrochemicalCell) {Q : ℝ} (hQ : 0 < Q) :
    quotientOf cell (potential cell Q) = Q := by
  unfold quotientOf potential
  have h1 := cell.n_ne_zero
  have h2 := cell.constants.F_ne_zero
  have h3 := cell.constants.R_ne_zero
  have h4 := T_ne_zero cell
  have hexp : cell.n * cell.constants.F *
      (cell.E_std - (cell.E_std - cell.constants.R * cell.T / (cell.n * cell.constants.F) *
        Real.log Q)) / (cell.constants.R * cell.T) = Real.log Q := by
    field_simp; ring
  rw [hexp, Real.exp_log hQ]

/--
`potential` 在 `Q > 0` 上是单射（中文）：若两个正反应商给出同一电位，则二者相等。

`potential` is injective on `Q > 0` (English): two positive quotients with the same
potential are equal.
-/
theorem potential_inj_on_pos (cell : ElectrochemicalCell) {Q₁ Q₂ : ℝ}
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (h : potential cell Q₁ = potential cell Q₂) : Q₁ = Q₂ := by
  have h' := quotientOf_potential cell hQ₁
  rw [h, quotientOf_potential cell hQ₂] at h'
  exact h'.symm

/--
反解的唯一性（中文）：对任意电位 `E`，存在唯一的 `Q > 0` 使 `potential cell Q = E`。

Uniqueness of the inversion (English): for every potential `E` there is exactly one
`Q > 0` with `potential cell Q = E`.
-/
theorem exists_unique_quotient (cell : ElectrochemicalCell) (E : ℝ) :
    ∃! Q, 0 < Q ∧ potential cell Q = E := by
  refine ⟨quotientOf cell E, ⟨quotientOf_pos cell E, potential_quotientOf cell E⟩, ?_⟩
  rintro Q ⟨hQ, hQe⟩
  have h' := quotientOf_potential cell hQ
  rw [hQe] at h'
  exact h'.symm

theorem quotientOf_injective (cell : ElectrochemicalCell) :
    Function.Injective (quotientOf cell) := by
  intro E₁ E₂ h
  have h' := potential_quotientOf cell E₁
  rw [h, potential_quotientOf cell E₂] at h'
  exact h'.symm

/-! ### The standard-state link under the functional reading -/

/--
标准态桥由卡片自身前提导出（中文）：在函数读法下——反应等温式与桥对一切 `Q > 0`
成立——若 `cell.E_std` 是单位反应商处的电位（`cell.E_std = E 1`），则
`ΔGStd = -nF·cell.E_std`。也就是说，主定理中的显式假设 `h_standard` 不是新的物理前提，
而是卡片两条方程在 `Q = 1` 处的取值。

The standard-state link follows from the card's own premises (English): under the
functional reading — the reaction isotherm and the bridge hold at every `Q > 0` — if
`cell.E_std` is the potential at unit reaction quotient (`cell.E_std = E 1`), then
`ΔGStd = -nF·cell.E_std`. Hence the explicit hypothesis `h_standard` of the primary theorem
is not a new physical premise but the two card equations evaluated at `Q = 1`.
-/
theorem standard_bridge_of_unit_quotient (cell : ElectrochemicalCell) (ΔGStd : ℝ)
    (ΔG E : ℝ → ℝ)
    (h_isotherm : ∀ Q, 0 < Q → ΔG Q = ΔGStd + cell.constants.R * cell.T * Real.log Q)
    (h_bridge : ∀ Q, 0 < Q → ΔG Q = cell.deltaG (E Q))
    (hE : cell.E_std = E 1) : ΔGStd = cell.deltaG cell.E_std := by
  have h1 := h_bridge 1 (by norm_num)
  have h2 := h_isotherm 1 (by norm_num)
  rw [Real.log_one, mul_zero, add_zero] at h2
  rw [hE, ← h2]
  exact h1

/--
负电子转移数使斜率为负（中文）：当 `n < 0` 时 `RT/(nF) < 0`。这说明卡片的 `n > 0` 对
“E 关于 Q 严格递减”是必需的。

A negative electron transfer number makes the slope negative (English): for `n < 0`,
`RT/(nF) < 0`. This shows that the card's `n > 0` is necessary for "E strictly decreasing
in Q".
-/
theorem slope_neg_of_neg (cell : ElectrochemicalCell) (hn : cell.n < 0) :
    cell.constants.R * cell.T / (cell.n * cell.constants.F) < 0 := by
  have hnF : cell.n * cell.constants.F < 0 := mul_neg_of_neg_of_pos hn cell.constants.F_pos
  have h : 0 < cell.constants.R * cell.T / (-(cell.n * cell.constants.F)) :=
    div_pos (RT_pos cell) (neg_pos_of_neg hnF)
  have e : cell.constants.R * cell.T / (cell.n * cell.constants.F)
      = -(cell.constants.R * cell.T / (-(cell.n * cell.constants.F))) := by
    rw [div_neg, neg_neg]
  rw [e]
  exact neg_lt_zero.mpr h

end


-- Structural closure for the concatenated copy: the accepted module
-- ends with its `namespace Nernst` still open (only the `noncomputable
-- section` is closed); close it here so the next copied module does not
-- nest inside it. No declaration is changed.
end Nernst

/-! ## Copied verbatim from `right_src/Proofs/Examples.lean` -/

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


/-! ## Copied verbatim from `right_src/Statements.lean` -/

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

