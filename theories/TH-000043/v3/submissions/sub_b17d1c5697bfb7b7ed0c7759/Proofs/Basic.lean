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
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
