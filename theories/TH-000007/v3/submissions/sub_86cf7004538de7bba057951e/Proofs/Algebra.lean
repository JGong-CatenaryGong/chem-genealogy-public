/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Algebra module: the real algebra of the two rate formulas.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率
  ω₀、势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.

  Content:
  * positivity of the shared Boltzmann factor, the prefactors and both
    rates (`expFactor_pos`, `prefactor_pos`, `tstPlateau_pos`,
    `highFrictionRate_pos`, `transmission_pos`);
  * the damping split `k_H = k_TST · (ω_b/γ)`
    (`highFrictionRate_eq_tst_mul_transmission`);
  * the one-direction comparison `k_H < k_TST` under `ω_b < γ`
    (`highFrictionRate_lt_tstPlateau_of_lt`).

  All proofs use only the field algebra of ℝ, the strict monotonicity of
  multiplication by a positive factor, and the positivity of `Real.exp`;
  the positivity of the parameters enters through the explicit
  `KramersModel` structure fields. No new physical premise is introduced.
  The converse direction and the iff form are card-level corollaries
  proved in the `Proofs` module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Minimal Mathlib tactic/order modules only; the umbrella `Mathlib`
  module is deliberately avoided.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic

namespace Kramers

/-- `2π` 为正（中文）：`0 < 2π`。

`2π` is positive: `0 < 2π`. -/
theorem two_pi_pos : (0:ℝ) < 2 * Real.pi := by positivity

/-- 共享 Boltzmann 因子为正（中文）：`0 < exp(−βE_b)`。

Positivity of the shared Boltzmann factor: `0 < exp(−βE_b)`. -/
theorem expFactor_pos (M : KramersModel) :
    0 < Real.exp (-(M.beta * M.Eb)) :=
  Real.exp_pos _

/-- 高摩擦前因子为正（中文）：`0 < ω₀ω_b/(2πγ)`，由 `ω₀, ω_b, γ > 0`
与 `2π > 0` 经实数正性得到。

Positivity of the high-friction prefactor: `0 < ω₀ω_b/(2πγ)`, from
`ω₀, ω_b, γ > 0` and `2π > 0` by real positivity. -/
theorem prefactor_pos (M : KramersModel) :
    0 < M.omega0 * M.omegab / (2 * Real.pi * M.gamma) :=
  div_pos (mul_pos M.omega0_pos M.omegab_pos)
    (mul_pos two_pi_pos M.gamma_pos)

/-- 过渡态平台为正（中文）：`0 < k_TST`；正前因子与正 Boltzmann 因子之积。

The transition-state plateau is positive: `0 < k_TST`; a product of a
positive prefactor and a positive Boltzmann factor. -/
theorem tstPlateau_pos (M : KramersModel) : 0 < tstPlateau M :=
  mul_pos (div_pos M.omega0_pos two_pi_pos) (expFactor_pos M)

/-- 高摩擦速率为正（中文）：`0 < k_H`；正前因子与正 Boltzmann 因子之积。

The high-friction rate is positive: `0 < k_H`; a product of a positive
prefactor and a positive Boltzmann factor. -/
theorem highFrictionRate_pos (M : KramersModel) : 0 < highFrictionRate M :=
  mul_pos (prefactor_pos M) (expFactor_pos M)

/-- 透射系数为正（中文）：`0 < ω_b/γ`，由 `0 < ω_b, 0 < γ` 得到。

The transmission coefficient is positive: `0 < ω_b/γ`, from
`0 < ω_b` and `0 < γ`. -/
theorem transmission_pos (M : KramersModel) : 0 < transmission M :=
  div_pos M.omegab_pos M.gamma_pos

/-- 阻尼分解（中文）：`k_H = k_TST · (ω_b/γ)`；压低完全由透射系数
`κ = ω_b/γ` 承载，Boltzmann 因子约去。

Damping split: `k_H = k_TST · (ω_b/γ)`; the suppression is carried
entirely by the transmission coefficient `κ = ω_b/γ`, the Boltzmann
factors cancel. -/
theorem highFrictionRate_eq_tst_mul_transmission (M : KramersModel) :
    highFrictionRate M = tstPlateau M * transmission M := by
  simp only [highFrictionRate, tstPlateau, transmission]
  ring

/-- 透射系数小于一的判据（中文）：`ω_b/γ < 1 ↔ ω_b < γ`。

Criterion for a transmission coefficient below one: `ω_b/γ < 1 ↔ ω_b < γ`. -/
theorem transmission_lt_one_iff (M : KramersModel) :
    transmission M < 1 ↔ M.omegab < M.gamma :=
  div_lt_one M.gamma_pos

/-- 高摩擦区的严格比较（正向，中文）：若 `ω_b < γ`，则
`k_H < k_TST`。这是卡片主不等式；由 `k_H = k_TST·(ω_b/γ)`、`k_TST > 0`
与 `ω_b/γ < 1` 经正因子严格单调性得到，非定义展开。

Strict high-friction comparison (forward direction): if `ω_b < γ`, then
`k_H < k_TST`. This is the card's main inequality; it follows from
`k_H = k_TST·(ω_b/γ)`, `k_TST > 0` and `ω_b/γ < 1` by the strict
monotonicity of multiplication by a positive factor — not a definitional
unfolding. -/
theorem highFrictionRate_lt_tstPlateau_of_lt (M : KramersModel)
    (h : M.omegab < M.gamma) :
    highFrictionRate M < tstPlateau M := by
  have hplateau : 0 < tstPlateau M := tstPlateau_pos M
  have hkappa : transmission M < 1 := (transmission_lt_one_iff M).2 h
  have hsplit : highFrictionRate M = tstPlateau M * transmission M :=
    highFrictionRate_eq_tst_mul_transmission M
  rw [hsplit]
  calc tstPlateau M * transmission M
      < tstPlateau M * 1 := mul_lt_mul_of_pos_left hkappa hplateau
    _ = tstPlateau M := by ring

end Kramers
