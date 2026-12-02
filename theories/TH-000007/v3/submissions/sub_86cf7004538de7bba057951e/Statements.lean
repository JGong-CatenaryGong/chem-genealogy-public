/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Statements module: the results claimed by the Theory Card and the
  concrete non-triviality witnesses.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率
  ω₀、势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。该比较以高摩擦渐近区为前提，不声称给出
  低摩擦区的完整 turnover 公式。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.
  This comparison is conditional on the high-friction asymptotic regime
  and does not assert the low-friction turnover formula.

  Results:
  * `highFrictionRate_lt_tstPlateau` — the primary (card) theorem: under
    the card's positive parameters and the regime condition `0 < ω_b < γ`
    (positivity of ω_b from the model, `ω_b < γ` as the explicit regime
    hypothesis), the high-friction rate is strictly below the plateau;
  * `rate_lt_tst_iff` (in `Proofs`) — the biconditional form of the same
    comparison;
  * concrete non-triviality witnesses in `Kramers.Examples`: a model
    satisfying `0 < ω_b < γ` with a strictly suppressed rate, the exact
    ratio `k_H = k_TST·(ω_b/γ)`, and the boundary model `ω_b = γ` where
    the rates coincide — showing the strictness hypothesis is essential,
    not vacuous.

  Scope notes: following the card, the regime condition is encoded
  exactly as the algebraic inequality `ω_b < γ` on top of the all-positive
  model; the high-friction asymptotic regime itself (the derivation of
  the two rate formulas from the Kramers/Fokker–Planck equation) is not
  formalized and is recorded in `report.json` (`premise_gaps`). No
  low-friction turnover formula is claimed.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace Kramers

/-- 主定理（中文）：在卡片全正参数的 Kramers 模型上，若高摩擦区条件
`ω_b < γ` 成立（`ω_b > 0` 由模型字段承载），则严格有
`k_H = (ω₀ω_b/(2πγ))exp(−βE_b) < (ω₀/(2π))exp(−βE_b) = k_TST`。
即：高摩擦渐近区的速率被阻尼相对过渡态平台严格压低。证明使用
`k_H = k_TST·(ω_b/γ)`、`k_TST > 0` 与 `ω_b/γ < 1` 的正因子严格单调性，
非定义展开。

Primary theorem: for a Kramers model with the card's all-positive
parameters, if the high-friction regime condition `ω_b < γ` holds
(`ω_b > 0` carried by the model fields), then strictly
`k_H = (ω₀ω_b/(2πγ))exp(−βE_b) < (ω₀/(2π))exp(−βE_b) = k_TST`.
That is, in the high-friction asymptotic regime the rate is strictly
suppressed below the transition-state plateau by the damping. The proof
uses `k_H = k_TST·(ω_b/γ)`, `k_TST > 0`, and `ω_b/γ < 1` with the strict
monotonicity of multiplication by a positive factor — not a definitional
unfolding. -/
theorem highFrictionRate_lt_tstPlateau (M : KramersModel)
    (h : M.omegab < M.gamma) :
    highFrictionRate M < tstPlateau M :=
  highFrictionRate_lt_tstPlateau_of_lt M h

namespace Examples

/-- 具体非平凡实例（中文）：`m = 1, γ = 3, ω₀ = 2, ω_b = 1, E_b = 1,
β = 1`，满足全部正性字段。

Concrete nontrivial instance: `m = 1, γ = 3, ω₀ = 2, ω_b = 1, E_b = 1,
β = 1`, satisfying every positivity field. -/
def demo : KramersModel where
  m := 1
  gamma := 3
  omega0 := 2
  omegab := 1
  Eb := 1
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- 实例满足高摩擦区条件（中文）：`0 < ω_b < γ`，即主定理的假设可满足。

The instance satisfies the high-friction regime condition:
`0 < ω_b < γ`, so the primary theorem's hypothesis is satisfiable. -/
theorem demo_condition :
    0 < demo.omegab ∧ demo.omegab < demo.gamma := by
  show (0:ℝ) < 1 ∧ (1:ℝ) < 3
  norm_num

/-- 实例上的严格压低（中文）：`k_H < k_TST` 对 `demo` 严格成立，主定理
的结论非空。

Strict suppression on the instance: `k_H < k_TST` holds strictly for
`demo`; the primary theorem's conclusion is non-vacuous. -/
theorem demo_strict : highFrictionRate demo < tstPlateau demo :=
  highFrictionRate_lt_tstPlateau demo demo_condition.2

/-- 实例上的精确压低比（中文）：`k_H = k_TST·(ω_b/γ)`，压低比恰为
`ω_b/γ = 1/3`。

Exact suppression ratio on the instance: `k_H = k_TST·(ω_b/γ)`, the
suppression factor being `ω_b/γ = 1/3`. -/
theorem demo_ratio :
    highFrictionRate demo = tstPlateau demo * transmission demo :=
  highFrictionRate_eq_tst_mul_transmission demo

/-- 实例上两速率均正（中文）：`0 < k_H` 且 `0 < k_TST`。

Both rates are positive on the instance: `0 < k_H` and `0 < k_TST`. -/
theorem demo_rates_pos :
    0 < highFrictionRate demo ∧ 0 < tstPlateau demo :=
  ⟨highFrictionRate_pos demo, tstPlateau_pos demo⟩

/-- 边界实例（中文）：`ω_b = γ` 的模型（其余参数同上风格），全部正性
字段仍成立。

Boundary instance: a model with `ω_b = γ` (other parameters as above);
every positivity field still holds. -/
def boundary : KramersModel where
  m := 1
  gamma := 1
  omega0 := 2
  omegab := 1
  Eb := 1
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- 边界上两速率相等（中文）：`ω_b = γ` 时 `k_H = k_TST`；说明主定理的
严格性假设 `ω_b < γ` 是本质的，不可放宽为 `ω_b ≤ γ`。

The rates coincide at the boundary: for `ω_b = γ`, `k_H = k_TST`; the
strictness hypothesis `ω_b < γ` of the primary theorem is essential and
cannot be weakened to `ω_b ≤ γ`. -/
theorem boundary_eq :
    highFrictionRate boundary = tstPlateau boundary := by
  simp only [highFrictionRate, tstPlateau, boundary]
  ring

/-- 边界上严格比较失效（中文）：`¬(k_H < k_TST)` 在 `ω_b = γ` 处成立，
与 `boundary_eq` 一致，确认主不等式在该边界不再严格。

The strict comparison fails at the boundary: `¬(k_H < k_TST)` at
`ω_b = γ`, consistent with `boundary_eq`, confirming the main inequality
is no longer strict at that boundary. -/
theorem boundary_not_strict :
    ¬(highFrictionRate boundary < tstPlateau boundary) := by
  rw [boundary_eq]
  exact lt_irrefl (tstPlateau boundary)

end Examples

/-- 模型类非空（中文）：Kramers 参数结构非空，`Examples.demo` 给出满足
全部正性字段的显式实例。

The model class is nonempty: `Examples.demo` gives an explicit instance
satisfying every positivity field. -/
instance : Inhabited KramersModel := ⟨Examples.demo⟩

end Kramers
