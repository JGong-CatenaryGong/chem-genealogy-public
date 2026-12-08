/-
  OBSS — proof module for the optical Bloch steady-state saturation theory.

  This file proves the algebraic and analytic facts behind the card:

  * the steady-state equations force
    `rhoEE = Ω² / (Γ² + 4Δ² + 2Ω²)` (the primary algebra);
  * an explicit steady state exists for every `Γ > 0` (including `Ω = 0`),
    so the conditional formula is not vacuous;
  * the closed form is nonnegative and strictly below `1/2`;
  * the resonant value is `Ω²/(Γ² + 2Ω²)`, increases strictly with `Ω²`,
    and tends to `1/2` as `Ω² → ∞`;
  * at fixed drive the maximum over real detuning is at `Δ = 0`, uniquely so
    for nonzero drive;
  * the half-maximum condition is `4Δ² = Γ² + 2Ω²`, giving the half-width
    `√(Γ² + 2Ω²)/2` and power broadening through the `2Ω²` term;
  * the standard saturation parameter `s = 2Ω²/Γ²` reproduces the same
    formulae.

  本文件证明卡片背后的代数与分析事实：稳态方程强制
  `rhoEE = Ω²/(Γ²+4Δ²+2Ω²)`；对每个 `Γ>0`（包括 `Ω=0`）存在显式稳态，
  因此条件公式非空；闭式非负且严格小于 `1/2`；共振值为
  `Ω²/(Γ²+2Ω²)`，随 `Ω²` 严格增加，并在 `Ω²→∞` 时趋于 `1/2`；固定驱动下
  实失谐上的最大值在 `Δ=0`（非零驱动时唯一）；半高条件为
  `4Δ² = Γ² + 2Ω²`，半高半宽为 `√(Γ²+2Ω²)/2`，功率展宽来自 `2Ω²` 项；
  标准饱和参数 `s = 2Ω²/Γ²` 给出同一组公式。
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace OBSS

open Filter

/-! ### The steady-state algebra / 稳态代数 -/

/-- **Steady-state algebra**: any solution of the three steady optical Bloch
equations with `Γ > 0` has excited population
`Ω² / (Γ² + 4Δ² + 2Ω²)`.

This is not a definitional unfolding: the proof eliminates the coherence
components from the coupled equations and derives the quadratic relation
`rhoEE * (Γ² + 4Δ² + 2Ω²) = Ω²`.

**稳态代数**：在 `Γ > 0` 下，三个稳态光学 Bloch 方程的任何解都满足
`ρ_ee = Ω²/(Γ² + 4Δ² + 2Ω²)`。证明从耦合方程中消去相干分量并推出二次关系
`ρ_ee * (Γ² + 4Δ² + 2Ω²) = Ω²`，不是定义展开。 -/
theorem steady_state_population_core (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) (s : BlochState)
    (hs : IsSteadyState Γ Ω Δ s) :
    s.rhoEE = excitedPopulation Γ Ω Δ := by
  obtain ⟨h1, h2, h3⟩ := hs
  unfold excitedPopulation
  have hΓne : Γ ≠ 0 := ne_of_gt hΓ
  -- Express the real coherence through the imaginary coherence.
  have hu : s.coherenceRe = -(2 * Δ * s.coherenceIm) / Γ := by
    field_simp
    linarith
  -- Eliminate the real coherence from the imaginary coherence equation.
  have hv : s.coherenceIm * (2 * Δ ^ 2 + Γ ^ 2 / 2)
      = Γ * Ω * (s.rhoEE - 1 / 2) := by
    have h3' := h3
    rw [hu] at h3'
    field_simp at h3'
    ring_nf at h3' ⊢
    linarith
  -- Combine with the population equation.
  have hfac : Γ * (s.rhoEE * (2 * Δ ^ 2 + Γ ^ 2 / 2)
      + Ω ^ 2 * (s.rhoEE - 1 / 2)) = 0 := by
    calc Γ * (s.rhoEE * (2 * Δ ^ 2 + Γ ^ 2 / 2)
          + Ω ^ 2 * (s.rhoEE - 1 / 2))
        = Γ * s.rhoEE * (2 * Δ ^ 2 + Γ ^ 2 / 2)
          + Ω * (Γ * Ω * (s.rhoEE - 1 / 2)) := by ring
      _ = Γ * s.rhoEE * (2 * Δ ^ 2 + Γ ^ 2 / 2)
          + Ω * (s.coherenceIm * (2 * Δ ^ 2 + Γ ^ 2 / 2)) := by rw [hv]
      _ = (Γ * s.rhoEE + Ω * s.coherenceIm) * (2 * Δ ^ 2 + Γ ^ 2 / 2) := by ring
      _ = 0 := by rw [h1]; ring
  have hdiv : s.rhoEE * (2 * Δ ^ 2 + Γ ^ 2 / 2)
      + Ω ^ 2 * (s.rhoEE - 1 / 2) = 0 := by
    exact (mul_eq_zero.mp hfac).resolve_left hΓne
  have hquad : s.rhoEE * (Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2) = Ω ^ 2 := by
    nlinarith [hdiv]
  have hden : Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  linarith [hquad]

/-- The explicit state `explicitState Γ Ω Δ` satisfies the steady optical
Bloch equations whenever `Γ > 0` and `Ω ≠ 0`.

当 `Γ > 0` 且 `Ω ≠ 0` 时，显式状态 `explicitState Γ Ω Δ` 满足稳态光学
Bloch 方程。 -/
theorem explicitState_isSteadyState (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) :
    IsSteadyState Γ Ω Δ (explicitState Γ Ω Δ) := by
  unfold IsSteadyState explicitState
  simp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hΩ]
    ring
  · field_simp [hΩ]
    ring
  · unfold excitedPopulation
    have hden : Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 ≠ 0 := by positivity
    field_simp [hΩ, hden]
    ring

/-- For nonzero drive, a steady state with the card's population exists.

非零驱动下，存在具有卡片布居的稳态。 -/
theorem steady_state_exists_nonzero (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) :
    ∃ s : BlochState, IsSteadyState Γ Ω Δ s ∧ s.rhoEE = excitedPopulation Γ Ω Δ :=
  ⟨explicitState Γ Ω Δ, explicitState_isSteadyState Γ Ω Δ hΓ hΩ, rfl⟩

/-- For every `Γ > 0` and all real `Ω, Δ`, a steady state with the card's
population exists.  For `Ω = 0` the state is the ground state
`rhoEE = u = v = 0`.

对每个 `Γ > 0` 与所有实 `Ω, Δ`，存在具有卡片布居的稳态；`Ω = 0` 时该状态
为基态 `rhoEE = u = v = 0`。 -/
theorem steady_state_exists_core (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    ∃ s : BlochState, IsSteadyState Γ Ω Δ s ∧ s.rhoEE = excitedPopulation Γ Ω Δ := by
  by_cases hΩ : Ω = 0
  · subst hΩ
    refine ⟨⟨0, 0, 0⟩, ?_, ?_⟩
    · unfold IsSteadyState
      simp
    · unfold excitedPopulation
      simp
  · exact steady_state_exists_nonzero Γ Ω Δ hΓ hΩ

/-! ### Bounds on the excited population / 激发态布居的界 -/

/-- The denominator `Γ² + 4Δ² + 2Ω²` is positive for `Γ > 0`.

当 `Γ > 0` 时分母 `Γ² + 4Δ² + 2Ω²` 为正。 -/
theorem excitedPopulation_den_pos (Γ : ℝ) (hΓ : 0 < Γ) (Ω Δ : ℝ) :
    0 < Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by
  positivity

/-- The excited population is nonnegative for `Γ > 0`.

当 `Γ > 0` 时激发态布居非负。 -/
theorem excitedPopulation_nonneg_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω Δ : ℝ) :
    0 ≤ excitedPopulation Γ Ω Δ := by
  unfold excitedPopulation
  positivity

/-- The excited population never exceeds `1/2`; in fact it is strictly below
`1/2` for every finite drive.

激发态布居不超过 `1/2`；事实上对每个有限驱动都严格小于 `1/2`。 -/
theorem excitedPopulation_lt_half_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω Δ : ℝ) :
    excitedPopulation Γ Ω Δ < 1 / 2 := by
  unfold excitedPopulation
  have hden : 0 < Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith [sq_pos_of_ne_zero (ne_of_gt hΓ), sq_nonneg Δ]

/-- The literal one-half bound `ρ_ee ≤ 1/2`.

字面的一分之界 `ρ_ee ≤ 1/2`。 -/
theorem excitedPopulation_le_half_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω Δ : ℝ) :
    excitedPopulation Γ Ω Δ ≤ 1 / 2 :=
  le_of_lt (excitedPopulation_lt_half_core Γ hΓ Ω Δ)

/-- On resonance the closed form reduces to `Ω²/(Γ² + 2Ω²)`.

在共振处闭式化为 `Ω²/(Γ² + 2Ω²)`。 -/
theorem excitedPopulation_zero_core (Γ Ω : ℝ) :
    excitedPopulation Γ Ω 0 = resonantPopulation Γ Ω := by
  unfold excitedPopulation resonantPopulation
  ring_nf

/-- `resonantPopulation` is the function `resonantPopulationSq` evaluated at
`x = Ω²`.

`resonantPopulation` 是 `resonantPopulationSq` 在 `x = Ω²` 处的值。 -/
theorem resonantPopulation_eq_sq_core (Γ Ω : ℝ) :
    resonantPopulation Γ Ω = resonantPopulationSq Γ (Ω ^ 2) := by
  unfold resonantPopulation resonantPopulationSq
  rfl

/-! ### Monotonicity and the saturation limit / 单调性与饱和极限 -/

/-- The resonant population increases monotonically with `Ω²`.

共振布居随 `Ω²` 单调增加。 -/
theorem resonantPopulationSq_mono_core (Γ : ℝ) (hΓ : 0 < Γ) :
    MonotoneOn (resonantPopulationSq Γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold resonantPopulationSq
  have hdx : 0 < Γ ^ 2 + 2 * x := by nlinarith [sq_nonneg Γ]
  have hdy : 0 < Γ ^ 2 + 2 * y := by nlinarith [sq_nonneg Γ]
  rw [div_le_div_iff₀ hdx hdy]
  nlinarith

/-- The resonant population increases strictly with `Ω²` on `Ω² ≥ 0`.

在 `Ω² ≥ 0` 上共振布居随 `Ω²` 严格增加。 -/
theorem resonantPopulationSq_strictMono_core (Γ : ℝ) (hΓ : 0 < Γ) :
    StrictMonoOn (resonantPopulationSq Γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold resonantPopulationSq
  have hΓ2 : 0 < Γ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hΓ)
  have hdx : 0 < Γ ^ 2 + 2 * x := by nlinarith
  have hdy : 0 < Γ ^ 2 + 2 * y := by nlinarith
  rw [div_lt_div_iff₀ hdx hdy]
  nlinarith

/-- As `Ω² → ∞` the resonant population tends to `1/2`.

当 `Ω² → ∞` 时共振布居趋于 `1/2`。 -/
theorem resonantPopulationSq_tendsto_half_core (Γ : ℝ) (hΓ : 0 < Γ) :
    Tendsto (resonantPopulationSq Γ) atTop (nhds (1 / 2)) := by
  have h2x : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have hden : Tendsto (fun x : ℝ => Γ ^ 2 + 2 * x) atTop atTop :=
    tendsto_atTop_mono (fun x => by nlinarith [sq_nonneg Γ]) h2x
  have hconst : Tendsto (fun x : ℝ => (Γ ^ 2 / 2) / (Γ ^ 2 + 2 * x))
      atTop (nhds 0) :=
    hden.const_div_atTop (Γ ^ 2 / 2)
  have hlim : Tendsto (fun x : ℝ => (1 : ℝ) / 2 - (Γ ^ 2 / 2) / (Γ ^ 2 + 2 * x))
      atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hconst
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hdenpos : Γ ^ 2 + 2 * x ≠ 0 := by nlinarith [sq_nonneg Γ, hx]
  unfold resonantPopulationSq
  field_simp [hdenpos]
  ring


/-- **Lorentzian detuning profile**: the closed form equals its resonant
value times `(Γ² + 2Ω²)/(Γ² + 2Ω² + 4Δ²)`.

**Lorentz 线型**：闭式等于其共振值乘以
`(Γ² + 2Ω²)/(Γ² + 2Ω² + 4Δ²)`。 -/
theorem excitedPopulation_lorentzian_core (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    excitedPopulation Γ Ω Δ =
      excitedPopulation Γ Ω 0 * (Γ ^ 2 + 2 * Ω ^ 2) /
        (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2) := by
  unfold excitedPopulation
  have hden : Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 ≠ 0 := by positivity
  have hden0 : Γ ^ 2 + 4 * 0 ^ 2 + 2 * Ω ^ 2 ≠ 0 := by positivity
  have hdenL : Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2 ≠ 0 := by positivity
  field_simp [hden, hden0, hdenL]
  ring

/-! ### Detuning maximum and power broadening / 失谐极大与功率展宽 -/

/-- At fixed drive, the excited population is maximal at zero detuning.

固定驱动下，激发态布居在零失谐处最大。 -/
theorem excitedPopulation_detuning_le_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω Δ : ℝ) :
    excitedPopulation Γ Ω Δ ≤ excitedPopulation Γ Ω 0 := by
  unfold excitedPopulation
  have hden : 0 < Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by positivity
  have hden0 : 0 < Γ ^ 2 + 4 * 0 ^ 2 + 2 * Ω ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hden0]
  nlinarith [sq_nonneg Ω, sq_nonneg Δ]

/-- For nonzero drive, equality with the resonant value holds exactly at
`Δ = 0`.

非零驱动下，与共振值相等当且仅当 `Δ = 0`。 -/
theorem excitedPopulation_detuning_eq_iff_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω : ℝ)
    (hΩ : Ω ≠ 0) (Δ : ℝ) :
    excitedPopulation Γ Ω Δ = excitedPopulation Γ Ω 0 ↔ Δ = 0 := by
  unfold excitedPopulation
  have hden : 0 < Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by positivity
  have hden0 : 0 < Γ ^ 2 + 4 * 0 ^ 2 + 2 * Ω ^ 2 := by positivity
  rw [div_eq_div_iff (ne_of_gt hden) (ne_of_gt hden0)]
  constructor
  · intro h
    have hprod : Ω ^ 2 * (4 * Δ ^ 2) = 0 := by nlinarith [h]
    have hΔ2 : Δ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact absurd h0 (pow_ne_zero 2 hΩ)
      · nlinarith
    exact sq_eq_zero_iff.mp hΔ2
  · intro h
    subst h
    ring

/-- **Power broadening**: the detuning at half maximum satisfies
`4Δ² = Γ² + 2Ω²`; the `2Ω²` term is the power-broadening contribution.

**功率展宽**：半高处的失谐满足 `4Δ² = Γ² + 2Ω²`；其中 `2Ω²` 项就是功率
展宽贡献。 -/
theorem power_broadening_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (Δ : ℝ) :
    excitedPopulation Γ Ω Δ = resonantPopulation Γ Ω / 2 ↔
      4 * Δ ^ 2 = Γ ^ 2 + 2 * Ω ^ 2 := by
  unfold excitedPopulation resonantPopulation
  have hden : 0 < Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by positivity
  have hden0 : 0 < Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  have hhalf : (Ω ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2)) / 2
      = Ω ^ 2 / (2 * (Γ ^ 2 + 2 * Ω ^ 2)) := by
    field_simp
  rw [hhalf]
  rw [div_eq_div_iff (ne_of_gt hden) (by positivity)]
  constructor
  · intro h
    have h' : 2 * (Γ ^ 2 + 2 * Ω ^ 2) = Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 :=
      mul_left_cancel₀ hΩ2 h
    nlinarith
  · intro h
    have h' : 2 * (Γ ^ 2 + 2 * Ω ^ 2) = Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by nlinarith
    rw [h']

/-- The square of the half-width at half maximum is
`(Γ² + 2Ω²)/4`.

半高半宽的平方为 `(Γ² + 2Ω²)/4`。 -/
theorem halfWidthHalfMaximum_sq_core (Γ Ω : ℝ) :
    (halfWidthHalfMaximum Γ Ω) ^ 2 = (Γ ^ 2 + 2 * Ω ^ 2) / 4 := by
  unfold halfWidthHalfMaximum
  rw [div_pow]
  have h : 0 ≤ Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  rw [Real.sq_sqrt h]
  norm_num

/-- The half-maximum detunings are exactly `±√(Γ² + 2Ω²)/2`.

半高失谐恰为 `±√(Γ² + 2Ω²)/2`。 -/
theorem detuning_half_maximum_iff_core (Γ : ℝ) (hΓ : 0 < Γ) (Ω : ℝ)
    (hΩ : Ω ≠ 0) (Δ : ℝ) :
    excitedPopulation Γ Ω Δ = resonantPopulation Γ Ω / 2 ↔
      Δ = halfWidthHalfMaximum Γ Ω ∨ Δ = - halfWidthHalfMaximum Γ Ω := by
  rw [power_broadening_core Γ hΓ Ω hΩ Δ]
  constructor
  · intro h
    have hsq : Δ ^ 2 = (halfWidthHalfMaximum Γ Ω) ^ 2 := by
      rw [halfWidthHalfMaximum_sq_core Γ Ω]
      nlinarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · intro h
    rcases h with h | h
    · subst h
      nlinarith [halfWidthHalfMaximum_sq_core Γ Ω]
    · subst h
      nlinarith [halfWidthHalfMaximum_sq_core Γ Ω]

/-- The half-width at half maximum is monotone in `Ω²`, so the `2Ω²` term
produces power broadening.

半高半宽关于 `Ω²` 单调，因此 `2Ω²` 项产生功率展宽。 -/
theorem halfWidthHalfMaximum_mono_core (Γ : ℝ) (_hΓ : 0 < Γ) {Ω₁ Ω₂ : ℝ}
    (h : Ω₁ ^ 2 ≤ Ω₂ ^ 2) :
    halfWidthHalfMaximum Γ Ω₁ ≤ halfWidthHalfMaximum Γ Ω₂ := by
  unfold halfWidthHalfMaximum
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.sqrt_le_sqrt
  nlinarith

/-! ### Saturation-parameter representation / 饱和参数表示 -/

/-- The resonant population in terms of the standard radiative saturation
parameter `s = 2Ω²/Γ²`: `ρ_res = s/(2(1+s))`.

用标准辐射饱和参数 `s = 2Ω²/Γ²` 表示共振布居：
`ρ_res = s/(2(1+s))`。 -/
theorem resonantPopulation_eq_saturation_core (Γ Ω : ℝ) (hΓ : 0 < Γ) :
    resonantPopulation Γ Ω =
      saturationParameter Γ Ω / (2 * (1 + saturationParameter Γ Ω)) := by
  unfold resonantPopulation saturationParameter
  have hΓ2 : Γ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΓ)
  field_simp [hΓ2]

/-- The full closed form in terms of the saturation parameter:
`ρ_ee = (s/2)/(1 + s + 4Δ²/Γ²)`.

用饱和参数表示完整闭式：
`ρ_ee = (s/2)/(1 + s + 4Δ²/Γ²)`。 -/
theorem excitedPopulation_eq_saturation_core (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    excitedPopulation Γ Ω Δ =
      (saturationParameter Γ Ω / 2) /
        (1 + saturationParameter Γ Ω + 4 * Δ ^ 2 / Γ ^ 2) := by
  unfold excitedPopulation saturationParameter
  have hΓ2 : Γ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΓ)
  have hden : Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 ≠ 0 := by positivity
  field_simp [hΓ2, hden]
  ring

end OBSS
