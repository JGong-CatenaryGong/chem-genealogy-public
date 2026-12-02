/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Proof aggregator and card-level corollaries.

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

  `Proofs.Algebra` contains the real algebra of the two rate formulas
  (positivity, the damping split `k_H = k_TST·(ω_b/γ)` and the forward
  strict comparison). This module adds the converse direction — the
  inequality forces `ω_b < γ`, since the common Boltzmann factor and
  prefactor are strictly positive — and packages both directions as the
  biconditional `rate_lt_tst_iff`, the relation-analysis interface of the
  artifact.

  No new physical premise is introduced here; the converse direction
  still assumes the card's positive parameters through the
  `KramersModel` structure fields.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Algebra

namespace Kramers

/-- 反向比较（中文）：若 `k_H < k_TST`，则 `ω_b < γ`。正向性是本质的：
两个速率共享严格正的前因子与 Boltzmann 因子，约去后只剩
`ω_b/γ < 1`。

Converse comparison: if `k_H < k_TST`, then `ω_b < γ`. Positivity is
essential: both rates share strictly positive prefactor and Boltzmann
factor, and cancelling them leaves `ω_b/γ < 1`. -/
theorem lt_of_highFrictionRate_lt_tstPlateau (M : KramersModel)
    (h : highFrictionRate M < tstPlateau M) :
    M.omegab < M.gamma := by
  have hplateau : 0 < tstPlateau M := tstPlateau_pos M
  have hsplit : highFrictionRate M = tstPlateau M * transmission M :=
    highFrictionRate_eq_tst_mul_transmission M
  rw [hsplit] at h
  have h1 : tstPlateau M * transmission M < tstPlateau M * 1 := by
    rw [mul_one]
    exact h
  have hkappa : transmission M < 1 := lt_of_mul_lt_mul_left h1 (le_of_lt hplateau)
  exact (transmission_lt_one_iff M).1 hkappa

/-- 双向判据（中文）：`k_H < k_TST ↔ ω_b < γ`。给定卡片的全正参数，
高摩擦压低成立当且仅当阻尼率严格大于势垒频率。该 iff 是本工件面向
关系分析的主接口之一。

Bidirectional criterion: `k_H < k_TST ↔ ω_b < γ`. Given the card's
all-positive parameters, the high-friction suppression holds if and only
if the damping rate strictly exceeds the barrier frequency. This iff is
one of the relation-analysis interfaces of the artifact. -/
theorem rate_lt_tst_iff (M : KramersModel) :
    highFrictionRate M < tstPlateau M ↔ M.omegab < M.gamma :=
  ⟨lt_of_highFrictionRate_lt_tstPlateau M, highFrictionRate_lt_tstPlateau_of_lt M⟩

end Kramers
