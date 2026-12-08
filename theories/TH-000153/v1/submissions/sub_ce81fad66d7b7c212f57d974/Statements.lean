/-
  TH-000153 — Time-Independent Schrödinger Equation and Stationary States
  Statements module.

  This module states the card-level results in the card's own orientation.

  * `tise_main` is the capstone: for a time-independent potential `V`, the
    product ansatz `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` solves the time-dependent
    Schrödinger equation if and only if `ψ` solves the time-independent
    Schrödinger equation `Ĥψ = Eψ`; moreover `|Ψ(x,t)|² = |ψ(x)|²` and the
    probability density is independent of time.
  * `stationary_density_deriv_zero` records the equivalent differential form
    `d|Ψ|²/dt = 0`.
  * `allowed_energy_statement` records that the allowed energies are precisely
    those `E` for which an admissible eigenfunction exists.
  * `superposition_statement` records that superpositions of stationary states
    need not be stationary.

  理论卡 TH-000153 —— 定态 Schrödinger 方程与定态，陈述模块。

  本模块按理论卡自身的方向陈述全部结论。

  * `tise_main` 是总定理：对不含时势场 `V`，乘积形式
    `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` 满足含时 Schrödinger 方程当且仅当 `ψ` 满足定态
    Schrödinger 方程 `Ĥψ = Eψ`；并且 `|Ψ(x,t)|² = |ψ(x)|²`，概率密度不随时间
    变化。
  * `stationary_density_deriv_zero` 记录等价微分形式 `d|Ψ|²/dt = 0`。
  * `allowed_energy_statement` 记录许可能量恰为存在许可本征函数的那些 `E`。
  * `superposition_statement` 记录定态的叠加不必是定态。
-/
import Proofs

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace TISE

variable (C : ChemLean.Kernel.PhysicalConstants)

/-- **Time-independent Schrödinger equation and stationary states (card form).**
For a time-independent potential `V` and a wavefunction `ψ` with energy `E`:
the product ansatz `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` solves the time-dependent
Schrödinger equation `iħ ∂ₜΨ = ĤΨ` if and only if `ψ` solves the time-independent
Schrödinger equation `Ĥψ = Eψ`; the probability density of the stationary state
is `|ψ(x)|²`, independent of time.

**定态 Schrödinger 方程与定态（理论卡形式）。** 对不含时势场 `V` 与能量为 `E`
的波函数 `ψ`：乘积形式 `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` 满足含时 Schrödinger 方程
`iħ ∂ₜΨ = ĤΨ` 当且仅当 `ψ` 满足定态 Schrödinger 方程 `Ĥψ = Eψ`；该定态的
概率密度为 `|ψ(x)|²`，不随时间变化。 -/
theorem tise_main (m : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ : ℝ → ℂ) :
    (SolvesTDSE C m V (stationaryWavefunction C E ψ) ↔ TISEEigen C m V ψ E) ∧
      (∀ x t : ℝ, density (stationaryWavefunction C E ψ) x t = Complex.normSq (ψ x)) ∧
      (∀ x t t' : ℝ,
        density (stationaryWavefunction C E ψ) x t =
          density (stationaryWavefunction C E ψ) x t') :=
  ⟨tdse_iff_tise C m V E ψ, density_stationary C E ψ,
    fun x t t' => density_time_independent C E ψ x t t'⟩

/-- The probability density of a stationary state has vanishing time derivative.

定态的概率密度对时间的导数为零。 -/
theorem stationary_density_deriv_zero (E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) :
    deriv (fun s : ℝ => density (stationaryWavefunction C E ψ) x s) t = 0 := by
  have hconst : (fun s : ℝ => density (stationaryWavefunction C E ψ) x s) =
      fun _ => Complex.normSq (ψ x) := by
    funext s
    exact density_stationary C E ψ x s
  rw [hconst, deriv_const]

/-- **Allowed energies (card form).** The allowed energies are precisely those
`E` for which an admissible eigenfunction with energy `E` exists.

**许可能量（理论卡形式）。** 许可能量恰为存在能量为 `E` 的许可本征函数的
那些 `E`。 -/
theorem allowed_energy_statement (m : ℝ) (V : ℝ → ℝ) (bc : (ℝ → ℂ) → Prop) (E : ℝ) :
    AllowedEnergy C m V bc E ↔
      ∃ ψ : ℝ → ℂ, Admissible bc ψ ∧ TISEEigen C m V ψ E ∧ ψ ≠ 0 :=
  allowedEnergy_iff C m V bc E

/-- **Superpositions need not be stationary (card form).** For the free
Hamiltonian, the superposition of the plane wave `e^{ikx}` and the constant state
is not a single stationary state.

**叠加不必是定态（理论卡形式）。** 对自由 Hamilton 量，平面波 `e^{ikx}` 与常数态
的叠加不是单个定态。 -/
theorem superposition_statement (m k : ℝ) (hm : 0 < m) (hk : k ≠ 0) :
    ¬ ∃ (E : ℝ) (ψ : ℝ → ℂ),
      ∀ x t, freeSuperposition C m k x t = stationaryWavefunction C E ψ x t :=
  superposition_not_stationary C m k hm hk

end TISE
