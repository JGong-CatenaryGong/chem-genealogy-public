/-
  TH-000152 — Time-Dependent Schrödinger Equation and Unitary Evolution
  Statements module.

  This module states the card-level results in the card's own orientation and
  provides exact witnesses.

  * `tdse_main` is the capstone for time-independent Hamiltonians: for a
    self-adjoint `Ĥ`, the exponential evolution `U(t) = e^{-iĤt/ħ}` is unitary,
    preserves the state norm, conserves the expectation value of `Ĥ`, and solves
    the time-dependent Schrödinger equation.
  * `tdse_time_dependent` is the card's general statement: for any Hermitian
    time-dependent Hamiltonian family and any differentiable solution, the norm
    is preserved and the squared norm has vanishing derivative.
  * `stationary_phase_statement` restates phase-only evolution of stationary
    states, and `superposition_preserved` restates preservation of superpositions.
  * The `L2` section instantiates the theory on the genuine square-integrable
    one-dimensional state space `L²(ℝ, ℂ)`.
  * The `Demo` section provides exact witnesses.  On the one-dimensional space
    `ℂ`, a time-dependent Hermitian Hamiltonian `Ĥ(t) = (ħπt/2) • 1` has the
    solution `Ψ(t) = e^{-iπt²/4}`; the norm is always `1` but the energy
    expectation changes with time, so observables need not be conserved.  With a
    constants structure having `ħ = 1`, the stationary state of the Hamiltonian
    `1` at time `π` has evolved to `-1`, proving that the evolution is
    non-trivial and phase-only.

  理论卡 TH-000152 —— 含时 Schrödinger 方程与酉演化，陈述模块。

  本模块按理论卡自身的方向陈述全部结论并提供精确见证。

  * `tdse_main` 是不含时 Hamilton 量的总定理：对自伴 `Ĥ`，指数演化
    `U(t) = e^{-iĤt/ħ}` 是酉算子，保持状态范数，保持 `Ĥ` 的期望值，并满足含时
    Schrödinger 方程。
  * `tdse_time_dependent` 是理论卡的一般陈述：对任意 Hermitian 含时 Hamilton
    量族及任意可微解，范数保持且平方范数的导数为零。
  * `stationary_phase_statement` 重述定态的纯相位演化，
    `superposition_preserved` 重述态叠加的保持。
  * `L2` 段在真正的平方可积一维状态空间 `L²(ℝ, ℂ)` 上实例化本理论。
  * `Demo` 段给出精确见证。在一维空间 `ℂ` 上，含时 Hermitian Hamilton 量
    `Ĥ(t) = (ħπt/2) • 1` 的解为 `Ψ(t) = e^{-iπt²/4}`；范数恒为 `1`，但能量
    期望值随时间改变，故可观测量不必守恒。取 `ħ = 1` 的常量结构，Hamilton 量
    `1` 的定态在时刻 `π` 演化为 `-1`，证明演化非平凡且只是相位演化。
-/
import Proofs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

open scoped InnerProductSpace

noncomputable section

namespace TDSE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## Card-level statements -/

/-- **Time-dependent Schrödinger equation and unitary evolution (card form).**
For a self-adjoint time-independent Hamiltonian `Ĥ` and a state `ψ`, the
evolution operator `U(t) = e^{-iĤt/ħ}` is unitary, the evolved state has the same
norm, the expectation value of `Ĥ` is conserved, and `U(t)ψ` solves the
time-dependent Schrödinger equation `iħ ∂ₜΨ = ĤΨ`.

**含时 Schrödinger 方程与酉演化（理论卡形式）。** 对自伴的不含时 Hamilton 量 `Ĥ`
与状态 `ψ`，演化算子 `U(t) = e^{-iĤt/ħ}` 是酉算子；演化后状态范数不变；`Ĥ` 的
期望值守恒；且 `U(t)ψ` 满足含时 Schrödinger 方程 `iħ ∂ₜΨ = ĤΨ`。 -/
theorem tdse_main (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (ψ : E) (t : ℝ) :
    evolution C H t ∈ unitary (E →L[ℂ] E) ∧
      ‖evolution C H t ψ‖ = ‖ψ‖ ∧
      energyExpectation H (evolution C H t ψ) = energyExpectation H ψ ∧
      HasDerivAt (fun s : ℝ => evolution C H s ψ)
        ((-(Complex.I : ℂ) / (reducedPlanck C : ℂ)) • H (evolution C H t ψ)) t :=
  ⟨evolution_unitary C H hH t,
    evolution_norm_preserved C H hH t ψ,
    energy_expectation_conserved C H hH ψ t,
    evolution_apply_hasDerivAt C H t ψ⟩

/-- **General Hermitian time-dependent Hamiltonians.**  If `Ĥ(t)` is self-adjoint
for every `t` and `Ψ` is a differentiable solution of `iħ ∂ₜΨ = Ĥ(t)Ψ`, then the
norm is preserved, `‖Ψ(t)‖ = ‖Ψ(0)‖`, and `d‖Ψ‖²/dt = 0`.

**一般 Hermitian 含时 Hamilton 量。** 若 `Ĥ(t)` 对每个 `t` 自伴，且 `Ψ` 是
`iħ ∂ₜΨ = Ĥ(t)Ψ` 的可微解，则范数保持，`‖Ψ(t)‖ = ‖Ψ(0)‖`，且
`d‖Ψ‖²/dt = 0`。 -/
theorem tdse_time_dependent (C : ChemLean.Kernel.PhysicalConstants)
    (H : ℝ → E →L[ℂ] E) (hH : ∀ t : ℝ, IsSelfAdjoint (H t))
    (Ψ : ℝ → E) (hΨ : SolvesTDSE C H Ψ) (t : ℝ) :
    ‖Ψ t‖ = ‖Ψ 0‖ ∧ HasDerivAt (fun s : ℝ => ‖Ψ s‖ ^ 2) 0 t :=
  ⟨norm_eq_of_tdse C H hH Ψ hΨ t, norm_sq_hasDerivAt_zero_of_tdse C H hH Ψ hΨ t⟩

/-- **Phase-only evolution of stationary states.**  If `Ĥψ = εψ`, then
`U(t)ψ = e^{-iεt/ħ}ψ`: the state stays in the same eigenline and only its phase
changes.

**定态的纯相位演化。** 若 `Ĥψ = εψ`，则 `U(t)ψ = e^{-iεt/ħ}ψ`：状态停留于同一
本征线，只有相位改变。 -/
theorem stationary_phase_statement (C : ChemLean.Kernel.PhysicalConstants)
    (H : E →L[ℂ] E) (ψ : E) (ε : ℂ) (hψ : H ψ = ε • ψ) (t : ℝ) :
    evolution C H t ψ =
      NormedSpace.exp (-(Complex.I * (t : ℂ) * ε / (reducedPlanck C : ℂ))) • ψ :=
  evolution_stationary C H ψ ε hψ t

/-- **Preservation of superpositions.**  The evolution is complex-linear, so a
superposition evolves into the corresponding superposition of the evolved
states, with its relative phases intact.

**态叠加的保持。** 演化是复线性的，故叠加态演化为各演化后状态的相应叠加，且相对
相位保持不变。 -/
theorem superposition_preserved (C : ChemLean.Kernel.PhysicalConstants)
    (H : E →L[ℂ] E) (t : ℝ) (a b : ℂ) (φ ψ : E) :
    evolution C H t (a • φ + b • ψ) = a • evolution C H t φ + b • evolution C H t ψ :=
  evolution_superposition C H t a b φ ψ

/-! ## Square-integrable one-dimensional states -/

/-- The one-dimensional square-integrable state space `L²(ℝ, ℂ)`. -/
abbrev L2State : Type := MeasureTheory.Lp ℂ 2
  (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- The card's normalization statement on the genuine square-integrable
one-dimensional state space: for a self-adjoint Hamiltonian on `L²(ℝ, ℂ)`, the
exponential evolution preserves the `L²` norm.

**平方可积一维态空间上的归一化。** 对 `L²(ℝ, ℂ)` 上的自伴 Hamilton 量，指数演化
保持 `L²` 范数。 -/
theorem l2_normalization_preserved (C : ChemLean.Kernel.PhysicalConstants)
    (H : L2State →L[ℂ] L2State) (hH : IsSelfAdjoint H) (ψ : L2State) (t : ℝ) :
    ‖evolution C H t ψ‖ = ‖ψ‖ :=
  evolution_norm_preserved C H hH t ψ

/-- The evolved `L²(ℝ, ℂ)` state solves the time-dependent Schrödinger equation. -/
theorem l2_solves_tdse (C : ChemLean.Kernel.PhysicalConstants)
    (H : L2State →L[ℂ] L2State) (ψ : L2State) :
    SolvesTDSE C (fun _ : ℝ => H) (fun t : ℝ => evolution C H t ψ) :=
  evolution_solvesTDSE C H ψ

/-! ## Exact witnesses -/

/-- A concrete constants structure with `ħ = 1`, used for exact numerical
witnesses.  The other constants are set to `1`; only the `h` field enters the
reduced Planck constant. -/
def demoConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 2 * Real.pi
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by positivity
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

theorem reducedPlanck_demo : reducedPlanck demoConstants = 1 := by
  unfold reducedPlanck demoConstants
  field_simp

/-- A time-dependent Hermitian Hamiltonian on the one-dimensional space `ℂ`:
`Ĥ(t) = (ħπt/2) • 1`. -/
def demoH (C : ChemLean.Kernel.PhysicalConstants) (t : ℝ) : ℂ →L[ℂ] ℂ :=
  ((reducedPlanck C * Real.pi * t / 2 : ℝ) : ℂ) • 1

/-- The corresponding solution `Ψ(t) = e^{-iπt²/4}`. -/
def demoPsi (t : ℝ) : ℂ :=
  Complex.exp ((-(Complex.I) * ((Real.pi : ℂ) / 4)) * (t : ℂ) ^ 2)

theorem demoH_selfAdjoint (C : ChemLean.Kernel.PhysicalConstants) (t : ℝ) :
    IsSelfAdjoint (demoH C t) := by
  unfold demoH
  change star (((reducedPlanck C * Real.pi * t / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
    (((reducedPlanck C * Real.pi * t / 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
  rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

theorem demoPsi_norm (t : ℝ) : ‖demoPsi t‖ = 1 := by
  unfold demoPsi
  have h : ((-(Complex.I) * ((Real.pi : ℂ) / 4)) * (t : ℂ) ^ 2) =
      ((-(Real.pi / 4) * t ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The time-dependent family `demoH` and state `demoPsi` solve the
Schrödinger equation. -/
theorem demo_solves_tdse (C : ChemLean.Kernel.PhysicalConstants) :
    SolvesTDSE C (demoH C) demoPsi := by
  intro t
  show HasDerivAt demoPsi ((-(Complex.I) / (reducedPlanck C : ℂ)) • demoH C t (demoPsi t)) t
  unfold demoPsi demoH
  have hsq : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
    have h := (hasDerivAt_pow (𝕜 := ℝ) 2 t).ofReal_comp
    convert h using 1
    · ext y
      push_cast
      ring
    · push_cast
      ring
  have hf : HasDerivAt (fun s : ℝ => (-(Complex.I) * ((Real.pi : ℂ) / 4)) * (s : ℂ) ^ 2)
      ((-(Complex.I) * ((Real.pi : ℂ) / 4)) * (2 * (t : ℂ))) t :=
    hsq.const_mul _
  have h := hf.cexp
  convert h using 1
  · simp only [smul_apply, one_apply_eq_self, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [reducedPlanck_ne_zero C]
    ring

/-- The energy expectation value of `demoH C t` in `demoPsi t`. -/
theorem demo_energy (C : ChemLean.Kernel.PhysicalConstants) (t : ℝ) :
    energyExpectation (demoH C t) (demoPsi t) = reducedPlanck C * Real.pi * t / 2 := by
  unfold energyExpectation demoH
  rw [RCLike.inner_apply']
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
  have hψ : (starRingEnd ℂ) (demoPsi t) * demoPsi t = 1 := by
    rw [RCLike.conj_mul, demoPsi_norm]
    norm_num
  rw [show (starRingEnd ℂ) (demoPsi t) *
        (((reducedPlanck C * Real.pi * t / 2 : ℝ) : ℂ) * demoPsi t) =
      ((reducedPlanck C * Real.pi * t / 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ) (demoPsi t) * demoPsi t) by ring]
  rw [hψ, mul_one]
  simp

/-- **Observables need not be conserved.**  With `ħ = 1`, the norm of the
solution is always `1`, but the energy expectation value changes between time
`0` and time `1`.  This is an exact counterexample to conservation of arbitrary
observables under Hermitian time-dependent Hamiltonians.

**可观测量不必守恒。** 取 `ħ = 1`，解的范数恒为 `1`，但能量期望值在时刻 `0` 与
时刻 `1` 之间发生改变。这是 Hermitian 含时 Hamilton 量下任意可观测量不必守恒的
精确反例。 -/
theorem demo_energy_changes :
    energyExpectation (demoH demoConstants 1) (demoPsi 1) ≠
      energyExpectation (demoH demoConstants 0) (demoPsi 0) := by
  rw [demo_energy, demo_energy, reducedPlanck_demo]
  intro h
  have hpi := Real.pi_pos
  linarith

theorem demo_norm_preserved (t : ℝ) :
    ‖demoPsi t‖ = ‖demoPsi 0‖ := by
  rw [demoPsi_norm, demoPsi_norm]

/-- Normalization preservation for the explicit time-dependent witness, obtained
from the general theorem rather than by direct computation. -/
theorem demo_norm_preserved_of_tdse (C : ChemLean.Kernel.PhysicalConstants) (t : ℝ) :
    ‖demoPsi t‖ = ‖demoPsi 0‖ :=
  norm_eq_of_tdse C (demoH C) (demoH_selfAdjoint C) demoPsi (demo_solves_tdse C) t

/-- **Non-trivial phase evolution.**  With `ħ = 1`, the stationary state `1` of
the Hamiltonian `1` evolves at time `π` to `-1`.

**非平凡相位演化。** 取 `ħ = 1`，Hamilton 量 `1` 的定态 `1` 在时刻 `π` 演化为
`-1`。 -/
theorem evolution_pi_demo :
    evolution demoConstants (1 : ℂ →L[ℂ] ℂ) Real.pi (1 : ℂ) = -1 := by
  have hψ : (1 : ℂ →L[ℂ] ℂ) (1 : ℂ) = (1 : ℂ) • (1 : ℂ) := by simp
  have h := evolution_stationary demoConstants (1 : ℂ →L[ℂ] ℂ) (1 : ℂ) (1 : ℂ) hψ Real.pi
  rw [reducedPlanck_demo] at h
  rw [h, ← Complex.exp_eq_exp_ℂ]
  have harg : (-(Complex.I * (Real.pi : ℂ) * 1 / ((1 : ℝ) : ℂ))) = -(Real.pi * Complex.I) := by
    norm_num
    ring
  rw [harg, Complex.exp_neg_pi_mul_I]
  simp

/-- The evolved state at time `π` is not the initial state: the evolution is not
the identity. -/
theorem evolution_pi_demo_ne_one :
    evolution demoConstants (1 : ℂ →L[ℂ] ℂ) Real.pi (1 : ℂ) ≠ 1 := by
  rw [evolution_pi_demo]
  norm_num

/-- The witness state remains normalized even though its phase has changed. -/
theorem evolution_pi_demo_norm :
    ‖evolution demoConstants (1 : ℂ →L[ℂ] ℂ) Real.pi (1 : ℂ)‖ = 1 := by
  rw [evolution_pi_demo]
  norm_num

end TDSE
