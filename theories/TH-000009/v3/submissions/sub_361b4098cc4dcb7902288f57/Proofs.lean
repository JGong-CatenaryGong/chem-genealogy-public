/-
  ChemRelation — proof module for the formal relation between
  TH-000009 Marcus Theory (Marcus 反应理论) and
  TH-000043 Nernst Equation (Nernst 方程).

  This module contains the real algebra of the conditional composition:
  under the explicit bridge `MarcusNernstBridge cell lam dG E`
  (`0 < λ`, `0 < n`, `dG = cell.deltaG E = -nFE`), the left Marcus
  quadratic and the right Nernst potential compose into

  * `barrierAtPotential_eq` — `ΔG‡ = (λ - nFE)²/(4λ)`;
  * `barrierAtPotential_eq_zero_iff` — `ΔG‡ = 0 ↔ E = λ/(nF)`;
  * `deltaG_potential_eq` — `cell.deltaG (Nernst.potential cell Q)
    = -nF·E° + RT·ln Q`;
  * `barrierAtQuotient_eq` — `ΔG‡(Q) = (λ + ΔG° + RT·ln Q)²/(4λ)`
    under the standard bridge `ΔG° = -nF·E°`;
  * `barrierAtQuotient_eq_zero_iff` — `ΔG‡(Q) = 0 ↔
    Q = exp((nF·E° - λ)/(RT))`;
  * `barrierAtPotential_zero` — at the electrochemical equilibrium
    `E = 0` (`ΔrG = 0`), `ΔG‡ = λ/4 > 0`;
  * `barrierlessPotential_pos` — `E‡ = λ/(nF) > 0` for `λ > 0`, `n > 0`;
  * `normalRegion_potential` / `invertedRegion_potential` — the Marcus
    normal/inverted regions translated to electrode potentials
    (normal: `E < E‡`; inverted: `E > E‡`);
  * `no_potential_only_barrier_formula` — no function of the electrode
    potential alone can equal the Marcus barrier for every `λ`, i.e. the
    Nernst data underdetermine the Marcus activation barrier.

  All statements are real algebra with the explicit hypotheses displayed in
  their signatures; no physical premise and no custom axiom is introduced.
  The bridge and the inherited model assumptions are recorded in
  `report.json` (`premise_gaps`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-! ## The Marcus barrier at an electrode potential -/

/-- Marcus 闭式在电位读法下展开（中文）：当 `dG = -nFE` 时，
`ΔG‡ = (λ + dG)²/(4λ) = (λ - nFE)²/(4λ)`。

The Marcus closed form in the potential reading: for `dG = -nFE`,
`ΔG‡ = (λ + dG)²/(4λ) = (λ - nFE)²/(4λ)`. -/
theorem barrierAtPotential_eq (cell : ElectrochemicalCell) (lam E : ℝ) :
    barrierAtPotential lam cell E =
      (lam - cell.n * cell.constants.F * E) ^ 2 / (4 * lam) := by
  unfold barrierAtPotential Marcus.barrier ElectrochemicalCell.deltaG
  ring

/-- 复合活化自由能非负（中文）：当 `λ > 0` 时，
`0 ≤ barrierAtPotential lam cell E`。

Nonnegativity of the composed activation free energy: for `λ > 0`,
`0 ≤ barrierAtPotential lam cell E`. -/
theorem barrierAtPotential_nonneg (cell : ElectrochemicalCell) (lam E : ℝ)
    (hlam : 0 < lam) : 0 ≤ barrierAtPotential lam cell E := by
  unfold barrierAtPotential
  exact Marcus.barrier_nonneg hlam _

/-- 电位读法下的无垒判据（中文）：当 `λ > 0` 时，
`barrierAtPotential lam cell E = 0 ↔ E = λ/(nF)`。这里用到
`nF ≠ 0`（由 kernel 的 `n ≠ 0` 与 `F > 0` 给出）。

Barrierless criterion in the potential reading: for `λ > 0`,
`barrierAtPotential lam cell E = 0 ↔ E = λ/(nF)`.  The proof uses
`nF ≠ 0` (from the kernel's `n ≠ 0` and `F > 0`). -/
theorem barrierAtPotential_eq_zero_iff (cell : ElectrochemicalCell) (lam E : ℝ)
    (hlam : 0 < lam) :
    barrierAtPotential lam cell E = 0 ↔ E = barrierlessPotential lam cell := by
  unfold barrierAtPotential barrierlessPotential
  rw [Marcus.barrier_eq_zero_iff hlam]
  unfold ElectrochemicalCell.deltaG
  constructor
  · intro h
    have h' : cell.n * cell.constants.F * E = lam := by linarith
    rw [eq_div_iff (Nernst.nF_ne_zero cell)]
    linarith
  · intro h
    rw [h]
    rw [mul_div_cancel₀ lam (Nernst.nF_ne_zero cell)]

/-- 标准态电化学驱动力下的 Marcus 闭式（中文）：若
`ΔG° = cell.deltaG cell.E_std = -nF·E°`，则
`ΔG‡(ΔG°) = (λ + ΔG°)²/(4λ)`。

Marcus closed form at the standard electrochemical driving force: if
`ΔG° = cell.deltaG cell.E_std = -nF·E°`, then
`ΔG‡(ΔG°) = (λ + ΔG°)²/(4λ)`. -/
theorem barrierAtStandard_eq (cell : ElectrochemicalCell) (lam ΔGStd : ℝ)
    (hstd : ΔGStd = cell.deltaG cell.E_std) :
    Marcus.barrier lam (cell.deltaG cell.E_std) =
      (lam + ΔGStd) ^ 2 / (4 * lam) := by
  rw [← hstd]
  rfl

/-! ## The Nernst potential as an electrochemical driving force -/

/-- Nernst 电位对应的反应 Gibbs 能（中文）：
`cell.deltaG (Nernst.potential cell Q)
 = -nF·E° + RT·ln Q`。当标准态桥
`ΔG° = -nF·E°` 成立时，右端正好是反应等温式
`ΔG = ΔG° + RT·ln Q`。

The reaction Gibbs energy corresponding to the Nernst potential:
`cell.deltaG (Nernst.potential cell Q) = -nF·E° + RT·ln Q`.  Under the
standard-state bridge `ΔG° = -nF·E°`, this is exactly the reaction
isotherm `ΔG = ΔG° + RT·ln Q`. -/
theorem deltaG_potential_eq (cell : ElectrochemicalCell) (Q : ℝ) :
    cell.deltaG (Nernst.potential cell Q) =
      -(cell.n * cell.constants.F * cell.E_std) +
        cell.constants.R * cell.T * Real.log Q := by
  unfold ElectrochemicalCell.deltaG Nernst.potential
  field_simp [cell.n_ne_zero, cell.constants.F_ne_zero]
  ring

/-- 复合 Marcus 活化自由能（中文）：设标准态桥
`ΔG° = cell.deltaG cell.E_std = -nF·E°`，则
`barrierAtQuotient lam cell Q
 = (λ + ΔG° + RT·ln Q)²/(4λ)`。
这是 Nernst 方程与 Marcus 二次式的条件组合。

Composed Marcus activation free energy: under the standard-state bridge
`ΔG° = cell.deltaG cell.E_std = -nF·E°`,
`barrierAtQuotient lam cell Q = (λ + ΔG° + RT·ln Q)²/(4λ)`.
This is the conditional composition of the Nernst equation with the
Marcus quadratic. -/
theorem barrierAtQuotient_eq (cell : ElectrochemicalCell) (lam ΔGStd Q : ℝ)
    (hstd : ΔGStd = cell.deltaG cell.E_std) :
    barrierAtQuotient lam cell Q =
      (lam + ΔGStd + cell.constants.R * cell.T * Real.log Q) ^ 2 / (4 * lam) := by
  unfold barrierAtQuotient Marcus.barrier
  rw [deltaG_potential_eq]
  have hstd' : ΔGStd = -(cell.n * cell.constants.F * cell.E_std) := hstd
  rw [hstd']
  ring

/-- 复合无垒判据（中文）：当 `λ > 0` 且 `Q > 0` 时，
`barrierAtQuotient lam cell Q = 0 ↔ Q = exp((nF·E° - λ)/(RT))`。
这是把电位读法的无垒判据 `E = λ/(nF)` 沿 Nernst 电位反解到反应商。

Composed barrierless criterion: for `λ > 0` and `Q > 0`,
`barrierAtQuotient lam cell Q = 0 ↔ Q = exp((nF·E° - λ)/(RT))`.
This inverts the potential-reading criterion `E = λ/(nF)` through the
Nernst potential to the reaction quotient. -/
theorem barrierAtQuotient_eq_zero_iff (cell : ElectrochemicalCell) (lam Q : ℝ)
    (hlam : 0 < lam) (hQ : 0 < Q) :
    barrierAtQuotient lam cell Q = 0 ↔ Q = barrierlessQuotient lam cell := by
  unfold barrierAtQuotient
  change barrierAtPotential lam cell (Nernst.potential cell Q) = 0 ↔
    Q = barrierlessQuotient lam cell
  rw [barrierAtPotential_eq_zero_iff cell lam (Nernst.potential cell Q) hlam]
  unfold barrierlessPotential barrierlessQuotient Nernst.potential
  have hnF : cell.n * cell.constants.F ≠ 0 := Nernst.nF_ne_zero cell
  have hRT : cell.constants.R * cell.T ≠ 0 := Nernst.RT_ne_zero cell
  constructor
  · intro h
    have h1 : cell.n * cell.constants.F * cell.E_std -
        cell.constants.R * cell.T * Real.log Q = lam := by
      have hmul := congrArg (fun x => cell.n * cell.constants.F * x) h
      have hs : cell.n * cell.constants.F *
          (cell.E_std - cell.constants.R * cell.T /
            (cell.n * cell.constants.F) * Real.log Q)
          = cell.n * cell.constants.F * cell.E_std -
            cell.constants.R * cell.T * Real.log Q := by
        field_simp [cell.n_ne_zero, cell.constants.F_ne_zero]
      have hr : cell.n * cell.constants.F *
          (lam / (cell.n * cell.constants.F)) = lam :=
        mul_div_cancel₀ lam hnF
      rw [hs, hr] at hmul
      exact hmul
    have hlog : Real.log Q =
        (cell.n * cell.constants.F * cell.E_std - lam) /
          (cell.constants.R * cell.T) := by
      rw [eq_div_iff hRT]
      linarith
    rw [← Real.exp_log hQ, hlog]
  · intro h
    have hlog : Real.log Q =
        (cell.n * cell.constants.F * cell.E_std - lam) /
          (cell.constants.R * cell.T) := by
      rw [h, Real.log_exp]
    rw [hlog]
    field_simp [cell.n_ne_zero, cell.constants.F_ne_zero,
      cell.constants.R_ne_zero, Nernst.T_ne_zero cell]
    ring

/-! ## The barrierless potential versus electrochemical equilibrium -/

/-- 电化学平衡电位处的 Marcus 垒（中文）：当 `E = 0`（即 `ΔrG = 0`）时，
`barrierAtPotential lam cell 0 = λ/4`。因此正重组能下
`ΔG‡(0) = λ/4 > 0`，Marcus 无垒点不是电化学平衡点。

The Marcus barrier at the electrochemical equilibrium potential: at `E = 0`
(i.e. `ΔrG = 0`), `barrierAtPotential lam cell 0 = λ/4`.  Hence for positive
reorganization energy `ΔG‡(0) = λ/4 > 0`, so the Marcus barrierless point
is not the electrochemical equilibrium point. -/
theorem barrierAtPotential_zero (cell : ElectrochemicalCell) (lam : ℝ)
    (hlam : 0 < lam) : barrierAtPotential lam cell 0 = lam / 4 := by
  unfold barrierAtPotential
  have h0 : cell.deltaG 0 = 0 := by
    unfold ElectrochemicalCell.deltaG
    ring
  rw [h0]
  exact Marcus.barrier_at_zero (ne_of_gt hlam)

/-- 无垒电位为正（中文）：当 `λ > 0`、`n > 0` 时，
`0 < E‡ = λ/(nF)`；而电化学平衡电位为 `0`，故两者可区分。

Positivity of the barrierless potential: for `λ > 0` and `n > 0`,
`0 < E‡ = λ/(nF)`; the electrochemical equilibrium potential is `0`, so the
two points are distinguishable. -/
theorem barrierlessPotential_pos (cell : ElectrochemicalCell) (lam : ℝ)
    (hlam : 0 < lam) (hn : 0 < cell.n) : 0 < barrierlessPotential lam cell := by
  unfold barrierlessPotential
  exact div_pos hlam (mul_pos hn cell.constants.F_pos)

/-- 无垒电位非零（中文）：当 `λ > 0`、`n > 0` 时，`E‡ ≠ 0`。

The barrierless potential is nonzero: for `λ > 0` and `n > 0`, `E‡ ≠ 0`. -/
theorem barrierlessPotential_ne_zero (cell : ElectrochemicalCell) (lam : ℝ)
    (hlam : 0 < lam) (hn : 0 < cell.n) : barrierlessPotential lam cell ≠ 0 :=
  ne_of_gt (barrierlessPotential_pos cell lam hlam hn)

/-- 无垒反应商为正（中文）：`Q‡ = exp((nF·E° - λ)/(RT)) > 0`。

The barrierless reaction quotient is positive:
`Q‡ = exp((nF·E° - λ)/(RT)) > 0`. -/
theorem barrierlessQuotient_pos (cell : ElectrochemicalCell) (lam : ℝ) :
    0 < barrierlessQuotient lam cell :=
  Real.exp_pos _

/-! ## Normal and inverted regions in the electrode potential -/

/-- 正常区在电位上的读法（中文）：当 `λ > 0` 时，若
`E₁ < E₂ ≤ E‡ = λ/(nF)`，则 `ΔG‡(E₂) < ΔG‡(E₁)`：在正常区提高电极电位
（增大驱动力）降低活化自由能。

The normal region in the potential reading: for `λ > 0`, if
`E₁ < E₂ ≤ E‡ = λ/(nF)`, then `ΔG‡(E₂) < ΔG‡(E₁)`: in the normal region,
raising the electrode potential (increasing the driving force) lowers the
activation free energy. -/
theorem normalRegion_potential (cell : ElectrochemicalCell) (lam E₁ E₂ : ℝ)
    (hlam : 0 < lam) (hn : 0 < cell.n) (hE₁ : E₁ < E₂)
    (hE₂ : E₂ ≤ barrierlessPotential lam cell) :
    barrierAtPotential lam cell E₂ < barrierAtPotential lam cell E₁ := by
  unfold barrierAtPotential
  have hnFpos : 0 < cell.n * cell.constants.F := Nernst.nF_pos cell hn
  have hdG₁ : -lam ≤ cell.deltaG E₂ := by
    unfold barrierlessPotential at hE₂
    have h' : cell.n * cell.constants.F * E₂ ≤ lam := by
      rw [le_div_iff₀ hnFpos] at hE₂
      linarith
    unfold ElectrochemicalCell.deltaG
    linarith
  have hdG₂ : cell.deltaG E₂ < cell.deltaG E₁ := by
    have hm := mul_lt_mul_of_pos_left hE₁ hnFpos
    unfold ElectrochemicalCell.deltaG
    nlinarith [hm]
  exact Marcus.normalRegion hlam hdG₁ hdG₂

/-- 反转区在电位上的读法（中文）：当 `λ > 0` 时，若
`E‡ = λ/(nF) ≤ E₁ < E₂`，则 `ΔG‡(E₁) < ΔG‡(E₂)`：在反转区继续提高电极电位
（增大驱动力）反而增大活化自由能。

The inverted region in the potential reading: for `λ > 0`, if
`E‡ = λ/(nF) ≤ E₁ < E₂`, then `ΔG‡(E₁) < ΔG‡(E₂)`: in the inverted region,
further raising the electrode potential (increasing the driving force)
increases the activation free energy. -/
theorem invertedRegion_potential (cell : ElectrochemicalCell) (lam E₁ E₂ : ℝ)
    (hlam : 0 < lam) (hn : 0 < cell.n)
    (hE₁ : barrierlessPotential lam cell ≤ E₁) (hE₁₂ : E₁ < E₂) :
    barrierAtPotential lam cell E₁ < barrierAtPotential lam cell E₂ := by
  unfold barrierAtPotential
  have hnFpos : 0 < cell.n * cell.constants.F := Nernst.nF_pos cell hn
  have hdG₁ : cell.deltaG E₂ < cell.deltaG E₁ := by
    have hm := mul_lt_mul_of_pos_left hE₁₂ hnFpos
    unfold ElectrochemicalCell.deltaG
    nlinarith [hm]
  have hdG₂ : cell.deltaG E₁ ≤ -lam := by
    unfold barrierlessPotential at hE₁
    have h' : lam ≤ cell.n * cell.constants.F * E₁ := by
      rw [div_le_iff₀ hnFpos] at hE₁
      linarith
    unfold ElectrochemicalCell.deltaG
    linarith
  exact Marcus.invertedRegion hlam hdG₁ hdG₂

/-! ## Nernst data do not fix the Marcus barrier -/

/-- Nernst 数据不能唯一决定 Marcus 垒（中文）：不存在只依赖电极电位
（因而与重组能 `λ` 无关）的函数 `φ`，使对所有 `λ > 0` 都有
`φ 0 = barrierAtPotential λ cell 0`。因为 `barrierAtPotential λ cell 0 = λ/4`
随 `λ` 变化（例如 `λ = 4` 给 `1`，`λ = 8` 给 `2`），Nernst 电位数据与
Marcus 重组能是独立参数；这排除了把关系误判为定义恒等式的可能。

Nernst data do not determine the Marcus barrier: there is no function `φ` of
the electrode potential alone (hence independent of the reorganization energy
`λ`) such that `φ 0 = barrierAtPotential λ cell 0` for every `λ > 0`.
Indeed `barrierAtPotential λ cell 0 = λ/4` varies with `λ` (e.g. `λ = 4`
gives `1`, `λ = 8` gives `2`), so the Nernst potential data and the Marcus
reorganization energy are independent parameters; this rules out reading the
relation as a definitional identity. -/
theorem no_potential_only_barrier_formula (cell : ElectrochemicalCell) :
    ¬ ∃ φ : ℝ → ℝ, ∀ lam : ℝ, 0 < lam →
        φ (0 : ℝ) = barrierAtPotential lam cell 0 := by
  rintro ⟨φ, hφ⟩
  have h4 : φ (0 : ℝ) = 1 := by
    have h := hφ 4 (by norm_num)
    rw [barrierAtPotential_zero cell 4 (by norm_num)] at h
    norm_num at h
    exact h
  have h8 : φ (0 : ℝ) = 2 := by
    have h := hφ 8 (by norm_num)
    rw [barrierAtPotential_zero cell 8 (by norm_num)] at h
    norm_num at h
    exact h
  linarith

end

end ChemRelation
