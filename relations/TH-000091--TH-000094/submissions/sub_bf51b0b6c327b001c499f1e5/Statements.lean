import Definitions

/-!
# 关系层：待证命题 / Relation layer: statements

六条组件命题与一个打包命题，全部只用两侧接口中的定义与定理陈述。
Six component statements plus the bundled proposition, stated only with the
definitions and theorems of the two interfaces.
-/

set_option maxHeartbeats 800000

namespace ChemRelation

/-- ① JC 的劈裂等于有效 Rabi 频率。 / The JC splitting equals the effective Rabi frequency. -/
def splittingMatchStatement : Prop :=
  ∀ (hbar g : ℝ) (n : ℕ), JC.spectralSplitting hbar g n = effRabi hbar g n

/-- ② 布居对应：左理论从基态出发的激发概率等于右理论从 `|e,n⟩` 出发的基态概率。
    Population correspondence: left excited probability (ground start) equals
    right ground probability (`|e,n⟩` start). -/
def populationStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ), 0 < g →
    RABI.excitedProbability 0 (effRabiUnit g n) t = JC.groundProb g n t

/-- ③ 布居互补：右理论两个布居之和为一。 / Population complement on the right side. -/
def complementStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ), JC.excitedProb g n t + JC.groundProb g n t = 1

/-- ④ 完全转移：在 `t = π/Ω` 处右理论的基态布居达到一。
    Complete transfer: at `t = π/Ω` the right ground population reaches one. -/
def transferStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ), 0 < g → JC.groundProb g n (Real.pi / effRabiUnit g n) = 1

/-- ⑤ 周期对应：右理论的基态布居以左理论的 `2π/Ω_R` 为周期。
    Period correspondence: the right ground population is periodic with the
    left theory's `2π/Ω_R`. -/
def periodStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ), 0 < g →
    JC.groundProb g n (t + 2 * Real.pi / effRabiUnit g n) = JC.groundProb g n t

/-- ⑥ 真空通道：`n = 0` 时有效频率为 `2g` 且严格为正（真空 Rabi 劈裂不消失）。
    Vacuum channel: for `n = 0` the effective frequency is `2g` and strictly
    positive (the vacuum Rabi splitting does not vanish). -/
def vacuumStatement : Prop :=
  ∀ g : ℝ, 0 < g → effRabiUnit g vacuumChannel = 2 * g ∧ 0 < effRabiUnit g vacuumChannel

/-- ⑦ 共振是真实前提：有失谐时左理论的转移振幅严格小于一。
    Resonance is a genuine hypothesis: with detuning the left transfer
    amplitude is strictly below one. -/
def detuningStatement : Prop :=
  ∀ Delta Omega : ℝ, Omega ≠ 0 → Delta ≠ 0 → RABI.transferAmplitude Delta Omega < 1

/-- 关系的主命题：参数映射、布居对应、互补、完全转移、周期与真空通道同时成立。
    The main proposition: parameter map, population correspondence, complement,
    complete transfer, period and vacuum channel hold together. -/
def Result (hbar g : ℝ) (n : ℕ) : Prop :=
  JC.spectralSplitting hbar g n = effRabi hbar g n ∧
  (0 < hbar → 0 < g →
    (∀ t, RABI.excitedProbability 0 (effRabiUnit g n) t = JC.groundProb g n t) ∧
    JC.groundProb g n (Real.pi / effRabiUnit g n) = 1 ∧
    (∀ t, JC.groundProb g n (t + 2 * Real.pi / effRabiUnit g n) = JC.groundProb g n t) ∧
    (∀ t, JC.excitedProb g n t + JC.groundProb g n t = 1) ∧
    0 < effRabiUnit g n ∧
    effRabiUnit g vacuumChannel = 2 * g)

/-- 非空见证命题：`ħ = 1`、`g = 1/2`、`n = 0` 的具体数值断言。
    Nonempty witness proposition: concrete numbers at `ħ = 1`, `g = 1/2`, `n = 0`. -/
def witnessStatement : Prop :=
  JC.spectralSplitting 1 (1 / 2) 0 = 1 ∧
  effRabiUnit (1 / 2) 0 = 1 ∧
  RABI.excitedProbability 0 1 (Real.pi / 2) = JC.groundProb (1 / 2) 0 (Real.pi / 2) ∧
  JC.groundProb (1 / 2) 0 Real.pi = 1

end ChemRelation
