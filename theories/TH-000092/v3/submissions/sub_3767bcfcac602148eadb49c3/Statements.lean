/-
  OBSS — main statements for the optical Bloch steady-state saturation
  theory (TH-000092).

  The primary theorem `OBSS.steady_state_population` states that any solution
  of the standard radiative steady optical Bloch equations with `Γ > 0` has
  excited population `Ω²/(Γ² + 4Δ² + 2Ω²)`.  The remaining public theorems
  record:

  * existence of a steady state for every `Γ > 0` (so the conditional formula
    is non-vacuous);
  * the bounds `0 ≤ ρ_ee ≤ 1/2`, with strict inequality for finite drive;
  * the resonant value `Ω²/(Γ² + 2Ω²)`;
  * monotonicity (and strict monotonicity) in `Ω²`;
  * the saturation limit `ρ_ee → 1/2` as `Ω² → ∞`;
  * the detuning maximum at `Δ = 0`, unique for nonzero drive;
  * the power-broadening half-maximum condition `4Δ² = Γ² + 2Ω²` and the
    half-width `√(Γ² + 2Ω²)/2`;
  * the saturation-parameter representations.

  主定理 `OBSS.steady_state_population` 指出：在 `Γ > 0` 下，标准辐射稳态
  光学 Bloch 方程的任何解都具有激发态布居
  `Ω²/(Γ² + 4Δ² + 2Ω²)`。其余公开定理给出：对每个 `Γ > 0` 存在稳态
  （条件公式非空）；界 `0 ≤ ρ_ee ≤ 1/2`（有限驱动下严格小于）；共振值
  `Ω²/(Γ² + 2Ω²)`；关于 `Ω²` 的单调性与严格单调性；饱和极限
  `Ω² → ∞` 时 `ρ_ee → 1/2`；实失谐上的最大值在 `Δ = 0`（非零驱动时唯一）；
  功率展宽半高条件 `4Δ² = Γ² + 2Ω²` 与半高半宽 `√(Γ² + 2Ω²)/2`；
  以及饱和参数表示。
-/
import Proofs

namespace OBSS

open Filter

/-! ### Primary results / 主结果 -/

/-- **Primary result**: every steady state of the standard radiative optical
Bloch equations with `Γ > 0` has excited population
`Ω² / (Γ² + 4Δ² + 2Ω²)`.

**主结果**：在 `Γ > 0` 下，标准辐射光学 Bloch 方程的每个稳态都具有激发态
布居 `Ω²/(Γ² + 4Δ² + 2Ω²)`。 -/
theorem steady_state_population (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) (s : BlochState)
    (hs : IsSteadyState Γ Ω Δ s) :
    s.rhoEE = excitedPopulation Γ Ω Δ :=
  steady_state_population_core Γ Ω Δ hΓ s hs

/-- For every `Γ > 0` and all real `Ω, Δ`, a steady state with the card's
population exists.  This excludes a vacuous reading of the conditional
formula.

对每个 `Γ > 0` 与所有实 `Ω, Δ`，存在具有卡片布居的稳态；这排除了条件公式
的空陈述读法。 -/
theorem steady_state_exists (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    ∃ s : BlochState, IsSteadyState Γ Ω Δ s ∧ s.rhoEE = excitedPopulation Γ Ω Δ :=
  steady_state_exists_core Γ Ω Δ hΓ

/-! ### Bounds / 界 -/

/-- The steady-state excited population is nonnegative for `Γ > 0`.

当 `Γ > 0` 时稳态激发态布居非负。 -/
theorem excited_population_nonneg (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    0 ≤ excitedPopulation Γ Ω Δ :=
  excitedPopulation_nonneg_core Γ hΓ Ω Δ

/-- The steady-state excited population never exceeds `1/2`.

稳态激发态布居不超过 `1/2`。 -/
theorem excited_population_le_half (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    excitedPopulation Γ Ω Δ ≤ 1 / 2 :=
  excitedPopulation_le_half_core Γ hΓ Ω Δ

/-- For finite drive the steady-state excited population is strictly below
`1/2`.

有限驱动下稳态激发态布居严格小于 `1/2`。 -/
theorem excited_population_lt_half (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    excitedPopulation Γ Ω Δ < 1 / 2 :=
  excitedPopulation_lt_half_core Γ hΓ Ω Δ

/-- On resonance the population is `Ω²/(Γ² + 2Ω²)`.

共振时布居为 `Ω²/(Γ² + 2Ω²)`。 -/
theorem excited_population_resonance (Γ Ω : ℝ) :
    excitedPopulation Γ Ω 0 = resonantPopulation Γ Ω :=
  excitedPopulation_zero_core Γ Ω

/-! ### Monotonicity in `Ω²` and the saturation limit / `Ω²` 单调性与饱和极限 -/

/-- The resonant population is monotone in `Ω²`.

共振布居关于 `Ω²` 单调。 -/
theorem resonant_population_monotone (Γ : ℝ) (hΓ : 0 < Γ) :
    MonotoneOn (resonantPopulationSq Γ) (Set.Ici 0) :=
  resonantPopulationSq_mono_core Γ hΓ

/-- The resonant population is strictly monotone in `Ω²` on `Ω² ≥ 0`.

在 `Ω² ≥ 0` 上共振布居关于 `Ω²` 严格单调。 -/
theorem resonant_population_strictMono (Γ : ℝ) (hΓ : 0 < Γ) :
    StrictMonoOn (resonantPopulationSq Γ) (Set.Ici 0) :=
  resonantPopulationSq_strictMono_core Γ hΓ

/-- Direct form: larger `Ω²` gives a larger resonant population.

直接形式：更大的 `Ω²` 给出更大的共振布居。 -/
theorem resonant_population_monotone_in_rabi_sq (Γ : ℝ) (hΓ : 0 < Γ)
    {Ω₁ Ω₂ : ℝ} (h : Ω₁ ^ 2 ≤ Ω₂ ^ 2) :
    excitedPopulation Γ Ω₁ 0 ≤ excitedPopulation Γ Ω₂ 0 := by
  rw [excitedPopulation_zero_core Γ Ω₁, excitedPopulation_zero_core Γ Ω₂,
    resonantPopulation_eq_sq_core Γ Ω₁, resonantPopulation_eq_sq_core Γ Ω₂]
  exact resonantPopulationSq_mono_core Γ hΓ (sq_nonneg Ω₁) (sq_nonneg Ω₂) h

/-- As `Ω² → ∞` the resonant population tends to `1/2`.

当 `Ω² → ∞` 时共振布居趋于 `1/2`。 -/
theorem resonant_population_tendsto_half (Γ : ℝ) (hΓ : 0 < Γ) :
    Tendsto (resonantPopulationSq Γ) atTop (nhds (1 / 2)) :=
  resonantPopulationSq_tendsto_half_core Γ hΓ

/-- **Lorentzian detuning profile**: `ρ(Δ)` equals its resonant value times
`(Γ² + 2Ω²)/(Γ² + 2Ω² + 4Δ²)`.

**Lorentz 线型**：`ρ(Δ)` 等于其共振值乘以
`(Γ² + 2Ω²)/(Γ² + 2Ω² + 4Δ²)`。 -/
theorem excited_population_lorentzian (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    excitedPopulation Γ Ω Δ =
      excitedPopulation Γ Ω 0 * (Γ ^ 2 + 2 * Ω ^ 2) /
        (Γ ^ 2 + 2 * Ω ^ 2 + 4 * Δ ^ 2) :=
  excitedPopulation_lorentzian_core Γ Ω Δ hΓ

/-! ### Detuning maximum / 失谐极大 -/

/-- At fixed drive, the maximum over real detuning occurs at `Δ = 0`.

固定驱动下，实失谐上的最大值在 `Δ = 0` 处。 -/
theorem detuning_max (Γ Ω : ℝ) (hΓ : 0 < Γ) (Δ : ℝ) :
    excitedPopulation Γ Ω Δ ≤ excitedPopulation Γ Ω 0 :=
  excitedPopulation_detuning_le_core Γ hΓ Ω Δ

/-- For nonzero drive, the maximum is attained exactly at `Δ = 0`.

非零驱动下，最大值恰在 `Δ = 0` 处取得。 -/
theorem detuning_max_eq_iff (Γ Ω : ℝ) (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (Δ : ℝ) :
    excitedPopulation Γ Ω Δ = excitedPopulation Γ Ω 0 ↔ Δ = 0 :=
  excitedPopulation_detuning_eq_iff_core Γ hΓ Ω hΩ Δ

/-! ### Power broadening / 功率展宽 -/

/-- **Power broadening**: the half-maximum detuning satisfies
`4Δ² = Γ² + 2Ω²`, where the `2Ω²` term is the power-broadening contribution.

**功率展宽**：半高失谐满足 `4Δ² = Γ² + 2Ω²`，其中 `2Ω²` 项是功率展宽贡献。 -/
theorem power_broadening (Γ Ω : ℝ) (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (Δ : ℝ) :
    excitedPopulation Γ Ω Δ = resonantPopulation Γ Ω / 2 ↔
      4 * Δ ^ 2 = Γ ^ 2 + 2 * Ω ^ 2 :=
  power_broadening_core Γ hΓ Ω hΩ Δ

/-- The half-maximum detunings are exactly `±√(Γ² + 2Ω²)/2`.

半高失谐恰为 `±√(Γ² + 2Ω²)/2`。 -/
theorem detuning_half_maximum (Γ Ω : ℝ) (hΓ : 0 < Γ) (hΩ : Ω ≠ 0) (Δ : ℝ) :
    excitedPopulation Γ Ω Δ = resonantPopulation Γ Ω / 2 ↔
      Δ = halfWidthHalfMaximum Γ Ω ∨ Δ = - halfWidthHalfMaximum Γ Ω :=
  detuning_half_maximum_iff_core Γ hΓ Ω hΩ Δ

/-- The square of the half-width at half maximum is `(Γ² + 2Ω²)/4`.

半高半宽的平方为 `(Γ² + 2Ω²)/4`。 -/
theorem halfWidthHalfMaximum_sq (Γ Ω : ℝ) :
    (halfWidthHalfMaximum Γ Ω) ^ 2 = (Γ ^ 2 + 2 * Ω ^ 2) / 4 :=
  halfWidthHalfMaximum_sq_core Γ Ω

/-- The half-width at half maximum is monotone in `Ω²`.

半高半宽关于 `Ω²` 单调。 -/
theorem halfWidthHalfMaximum_mono (Γ : ℝ) (hΓ : 0 < Γ) {Ω₁ Ω₂ : ℝ}
    (h : Ω₁ ^ 2 ≤ Ω₂ ^ 2) :
    halfWidthHalfMaximum Γ Ω₁ ≤ halfWidthHalfMaximum Γ Ω₂ :=
  halfWidthHalfMaximum_mono_core Γ hΓ h

/-! ### Saturation parameter / 饱和参数 -/

/-- The resonant population in terms of `s = 2Ω²/Γ²`.

用 `s = 2Ω²/Γ²` 表示共振布居。 -/
theorem resonant_population_eq_saturation (Γ Ω : ℝ) (hΓ : 0 < Γ) :
    resonantPopulation Γ Ω =
      saturationParameter Γ Ω / (2 * (1 + saturationParameter Γ Ω)) :=
  resonantPopulation_eq_saturation_core Γ Ω hΓ

/-- The full closed form in terms of `s = 2Ω²/Γ²`.

用 `s = 2Ω²/Γ²` 表示完整闭式。 -/
theorem excited_population_eq_saturation (Γ Ω Δ : ℝ) (hΓ : 0 < Γ) :
    excitedPopulation Γ Ω Δ =
      (saturationParameter Γ Ω / 2) /
        (1 + saturationParameter Γ Ω + 4 * Δ ^ 2 / Γ ^ 2) :=
  excitedPopulation_eq_saturation_core Γ Ω Δ hΓ

/-! ### Concrete non-vacuity witnesses / 具体非空性见证 -/

/-- Concrete steady-state witness at `Γ = Ω = 1`, `Δ = 0`:
`⟨1/3, 0, -1/3⟩` solves the equations and has the card's population `1/3`.

`Γ = Ω = 1`、`Δ = 0` 的具体稳态见证：`⟨1/3, 0, -1/3⟩` 满足方程，且布居为
卡片值 `1/3`。 -/
theorem steady_state_witness :
    IsSteadyState 1 1 0 ⟨1 / 3, 0, -1 / 3⟩ ∧
      (⟨1 / 3, 0, -1 / 3⟩ : BlochState).rhoEE = excitedPopulation 1 1 0 := by
  constructor
  · unfold IsSteadyState
    norm_num
  · norm_num [excitedPopulation]

/-- Concrete existence witness at `Γ = 1`, `Ω = 2`, `Δ = 3/2`, where the card's
population is `2/9`.

`Γ = 1`、`Ω = 2`、`Δ = 3/2` 的具体存在性见证，卡片布居为 `2/9`。 -/
theorem steady_state_exists_witness :
    ∃ s : BlochState, IsSteadyState 1 2 (3 / 2) s ∧ s.rhoEE = 2 / 9 := by
  obtain ⟨s, hs, hr⟩ := steady_state_exists 1 2 (3 / 2) (by norm_num)
  exact ⟨s, hs, by rw [hr]; norm_num [excitedPopulation]⟩

/-- Concrete bound witness: at `Γ = Ω = 1`, `Δ = 0` the population is `1/3`,
which is positive and strictly below `1/2`.

具体界见证：`Γ = Ω = 1`、`Δ = 0` 时布居为 `1/3`，为正且严格小于 `1/2`。 -/
theorem excited_population_bounds_witness :
    excitedPopulation 1 1 0 = 1 / 3 ∧
      0 < excitedPopulation 1 1 0 ∧
      excitedPopulation 1 1 0 < 1 / 2 := by
  constructor
  · norm_num [excitedPopulation]
  · constructor <;> norm_num [excitedPopulation]

/-- Concrete power-broadening witness at `Γ = 1`, `Ω = 2`, `Δ = 3/2`: the
population is exactly half the resonant value and `4Δ² = Γ² + 2Ω² = 9`.

`Γ = 1`、`Ω = 2`、`Δ = 3/2` 的具体功率展宽见证：布居恰为共振值的一半，
且 `4Δ² = Γ² + 2Ω² = 9`。 -/
theorem power_broadening_witness :
    excitedPopulation 1 2 (3 / 2) = resonantPopulation 1 2 / 2 ∧
      (4 : ℝ) * (3 / 2 : ℝ) ^ 2 = (1 : ℝ) ^ 2 + 2 * (2 : ℝ) ^ 2 := by
  constructor
  · norm_num [excitedPopulation, resonantPopulation]
  · norm_num

/-- Concrete detuning-maximum witness: at `Γ = Ω = 1`, the detuned population
`ρ(1) = 1/7` is strictly smaller than the resonant `ρ(0) = 1/3`.

具体失谐极大见证：`Γ = Ω = 1` 时，失谐布居 `ρ(1) = 1/7` 严格小于共振
`ρ(0) = 1/3`。 -/
theorem detuning_max_witness :
    excitedPopulation 1 1 1 < excitedPopulation 1 1 0 ∧
      excitedPopulation 1 1 0 = 1 / 3 := by
  constructor <;> norm_num [excitedPopulation]

/-- Concrete monotonicity witness: `resonantPopulationSq 1 0 = 0` is strictly
smaller than `resonantPopulationSq 1 1 = 1/3`.

具体单调性见证：`resonantPopulationSq 1 0 = 0` 严格小于
`resonantPopulationSq 1 1 = 1/3`。 -/
theorem resonant_monotone_witness :
    resonantPopulationSq 1 0 < resonantPopulationSq 1 1 ∧
      resonantPopulationSq 1 1 = 1 / 3 := by
  constructor <;> norm_num [resonantPopulationSq]

/-- Concrete approach-to-saturation witness: at `Ω² = 100` and `Γ = 1` the
resonant population is `100/201`, which is below `1/2` by `1/402`.

具体趋饱和见证：`Ω² = 100`、`Γ = 1` 时共振布居为 `100/201`，比 `1/2` 小
`1/402`。 -/
theorem resonant_approach_witness :
    resonantPopulationSq 1 100 = 100 / 201 ∧
      resonantPopulationSq 1 100 < 1 / 2 ∧
      1 / 2 - resonantPopulationSq 1 100 = 1 / 402 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [resonantPopulationSq]

end OBSS
