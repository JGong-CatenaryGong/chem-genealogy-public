/-
  OBSS — root module for TH-000092, optical Bloch steady-state saturation.

  Model / 模型:
  A two-level emitter driven near resonance, with population decay rate `Γ`,
  Rabi frequency `Ω`, detuning `Δ`, no pure dephasing and no incoherent
  pumping, in the standard radiative Bloch convention (coherence decay
  `Γ/2`, coupling `Ω/2`, unit trace).  The steady-state equations are

  * `0 = -Γ ρ_ee - Ω v`,
  * `0 = -(Γ/2) u - Δ v`,
  * `0 = Δ u - (Γ/2) v + (Ω/2)(2ρ_ee - 1)`,

  where `u + i v` is the rotating-frame coherence.  These are encoded by
  `OBSS.IsSteadyState`.

  Established / 已建立:
  * `OBSS.steady_state_population`: for `Γ > 0`, every steady state has
    `ρ_ee = Ω²/(Γ² + 4Δ² + 2Ω²)`.
  * `OBSS.steady_state_exists`: for every `Γ > 0` and all `Ω, Δ`, such a
    steady state exists.
  * `OBSS.excited_population_le_half` and
    `OBSS.excited_population_lt_half`: `0 ≤ ρ_ee ≤ 1/2`, strictly below `1/2`
    for finite drive.
  * `OBSS.excited_population_resonance`: on resonance,
    `ρ_ee = Ω²/(Γ² + 2Ω²)`.
  * `OBSS.resonant_population_monotone` and
    `OBSS.resonant_population_strictMono`: the resonant value is monotone
    (indeed strictly monotone) in `Ω²`.
  * `OBSS.resonant_population_tendsto_half`: the resonant value tends to
    `1/2` as `Ω² → ∞`.
  * `OBSS.detuning_max` and `OBSS.detuning_max_eq_iff`: at fixed drive the
    maximum over real detuning is at `Δ = 0`, uniquely for nonzero drive.
  * `OBSS.power_broadening`, `OBSS.detuning_half_maximum` and
    `OBSS.halfWidthHalfMaximum_sq`: the half-maximum condition is
    `4Δ² = Γ² + 2Ω²`, with half-width `√(Γ² + 2Ω²)/2`, exhibiting power
    broadening through the `2Ω²` term.
  * `OBSS.resonant_population_eq_saturation` and
    `OBSS.excited_population_eq_saturation`: the same formulae in terms of
    the standard radiative saturation parameter `s = 2Ω²/Γ²`.

  已建立：主定理给出稳态布居闭式；对每个 `Γ > 0` 存在稳态；布居非负且
  不超过 `1/2`（有限驱动下严格小于）；共振值为 `Ω²/(Γ² + 2Ω²)`；共振值
  关于 `Ω²` 单调（且严格单调）；`Ω² → ∞` 时趋于 `1/2`；固定驱动下实失谐
  最大值在 `Δ = 0`（非零驱动时唯一）；半高条件 `4Δ² = Γ² + 2Ω²`、半高
  半宽 `√(Γ² + 2Ω²)/2`，体现 `2Ω²` 项的功率展宽；以及用标准辐射饱和
  参数 `s = 2Ω²/Γ²` 表示的等价公式。

  Not claimed / 未声称:
  * no dynamical derivation of convergence to the steady state, no stability
    analysis of the optical Bloch ODE;
  * no pure-dephasing model: the card's stated formula is for the radiative
    case with coherence decay exactly `Γ/2`, and the modification of the
    saturation parameters by additional pure dephasing is not formalized;
  * no numerical values of `Γ`, `Ω`, `Δ` and no unit conversion beyond the
    coherent angular-frequency reading of the parameters.

  未声称：不从动力学证明稳态收敛性，也不分析光学 Bloch 常微分方程的稳定性；
  不形式化纯退相模型（卡片公式对应相干衰减恰为 `Γ/2` 的辐射情形，额外纯
  退相对饱和参数的修改未形式化）；不固定 `Γ`、`Ω`、`Δ` 的数值，也不做
  相干角频率解读之外的单位换算。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

namespace OBSS

end OBSS

/-! Axiom audit of the primary declaration and the main public results.
The expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms OBSS.steady_state_population
#print axioms OBSS.steady_state_exists
#print axioms OBSS.excited_population_le_half
#print axioms OBSS.excited_population_lt_half
#print axioms OBSS.excited_population_resonance
#print axioms OBSS.resonant_population_monotone
#print axioms OBSS.resonant_population_strictMono
#print axioms OBSS.resonant_population_tendsto_half
#print axioms OBSS.excited_population_lorentzian
#print axioms OBSS.detuning_max
#print axioms OBSS.detuning_max_eq_iff
#print axioms OBSS.power_broadening
#print axioms OBSS.detuning_half_maximum
#print axioms OBSS.halfWidthHalfMaximum_sq
#print axioms OBSS.resonant_population_eq_saturation
#print axioms OBSS.excited_population_eq_saturation
#print axioms OBSS.steady_state_witness
#print axioms OBSS.steady_state_exists_witness
#print axioms OBSS.excited_population_bounds_witness
#print axioms OBSS.power_broadening_witness
#print axioms OBSS.detuning_max_witness
#print axioms OBSS.resonant_monotone_witness
#print axioms OBSS.resonant_approach_witness
