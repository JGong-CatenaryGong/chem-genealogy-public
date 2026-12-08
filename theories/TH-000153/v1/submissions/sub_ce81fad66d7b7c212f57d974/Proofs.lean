/-
  TH-000153 — Time-Independent Schrödinger Equation and Stationary States
  Proofs module.

  The mathematical development follows the theory card.

  1. The stationary phase factor `e^{-iEt/ħ}` has unit modulus and satisfies
     `iħ d/dt e^{-iEt/ħ} = E e^{-iEt/ħ}`.
  2. Substituting the product ansatz `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` into the
     time-dependent Schrödinger equation gives, for every `x` and `t`, an exact
     equivalence between `iħ ∂ₜΨ = ĤΨ` and the time-independent equation
     `Ĥψ = Eψ`.  The spatial derivative acts only on `ψ`, the time derivative only
     on the phase.
  3. Consequently `|Ψ(x,t)|² = |ψ(x)|²` is independent of time.
  4. Allowed energies are exactly the energies of admissible eigenfunctions.
  5. A superposition of stationary states need not be stationary: for the free
     Hamiltonian, the superposition of the plane wave `e^{ikx}` (energy
     `ħ²k²/(2m)`) and the constant state (energy `0`) has density `4` at time
     `0` and density `0` at time `πħ/E`; hence it cannot be written as a single
     stationary state.

  理论卡 TH-000153 —— 定态 Schrödinger 方程与定态，证明模块。

  数学论证按理论卡展开。

  1. 定态相位因子 `e^{-iEt/ħ}` 的模为 1，且满足
     `iħ d/dt e^{-iEt/ħ} = E e^{-iEt/ħ}`。
  2. 将乘积形式 `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` 代入含时 Schrödinger 方程，对每个
     `x` 与 `t` 得到 `iħ ∂ₜΨ = ĤΨ` 与定态方程 `Ĥψ = Eψ` 的精确等价。空间导数
     只作用于 `ψ`，时间导数只作用于相位。
  3. 于是 `|Ψ(x,t)|² = |ψ(x)|²` 不随时间变化。
  4. 许可能量恰为许可本征函数的能量。
  5. 定态的叠加不必是定态：对自由 Hamilton 量，平面波 `e^{ikx}`
     （能量 `ħ²k²/(2m)`）与常数态（能量 `0`）的叠加在时刻 `0` 的密度为 `4`，
     在时刻 `πħ/E` 的密度为 `0`；因此它不能写成单个定态。
-/
import Definitions

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace TISE

variable (C : ChemLean.Kernel.PhysicalConstants)

/-! ## The stationary phase -/

/-- The phase factor written in the card's form `e^{-iEt/ħ}`.

以理论卡形式 `e^{-iEt/ħ}` 书写的相位因子。 -/
theorem phase_eq_card (E t : ℝ) :
    phase C E t = Complex.exp (-(E * t / reducedPlanck C) * Complex.I) := by
  unfold phase
  rfl

theorem phase_zero (E : ℝ) : phase C E 0 = 1 := by
  simp [phase]

theorem phase_norm (E t : ℝ) : ‖phase C E t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  have hre : (-((E : ℂ) * (↑t : ℂ) / (↑(reducedPlanck C) : ℂ)) * Complex.I).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

theorem phase_normSq (E t : ℝ) : Complex.normSq (phase C E t) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase_norm]
  norm_num

theorem phase_ne_zero (E t : ℝ) : phase C E t ≠ 0 := by
  intro h
  have h1 := phase_norm C E t
  rw [h, norm_zero] at h1
  norm_num at h1

/-- The phase factor is differentiable with derivative
`-(E/ħ)·i·e^{-iEt/ħ}`.

相位因子的导数为 `-(E/ħ)·i·e^{-iEt/ħ}`。 -/
theorem phase_hasDerivAt (E t : ℝ) :
    HasDerivAt (phase C E) (-(E / reducedPlanck C) * Complex.I * phase C E t) t := by
  have h0 : HasDerivAt (fun s : ℝ => (↑s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ => (E : ℂ) * (↑s : ℂ)) ((E : ℂ) * 1) t :=
    h0.const_mul (E : ℂ)
  have h2 : HasDerivAt (fun s : ℝ => (E : ℂ) * (↑s : ℂ) / (↑(reducedPlanck C) : ℂ))
      ((E : ℂ) * 1 / (↑(reducedPlanck C) : ℂ)) t := h1.div_const _
  have h3 : HasDerivAt (fun s : ℝ => -((E : ℂ) * (↑s : ℂ) / (↑(reducedPlanck C) : ℂ)))
      (-((E : ℂ) * 1 / (↑(reducedPlanck C) : ℂ))) t := h2.neg
  have h4 : HasDerivAt
      (fun s : ℝ => -((E : ℂ) * (↑s : ℂ) / (↑(reducedPlanck C) : ℂ)) * Complex.I)
      (-((E : ℂ) * 1 / (↑(reducedPlanck C) : ℂ)) * Complex.I) t := h3.mul_const Complex.I
  have h5 := h4.cexp
  unfold phase
  convert h5 using 1
  ring

theorem phase_time_deriv (E t : ℝ) :
    deriv (phase C E) t = -(E / reducedPlanck C) * Complex.I * phase C E t :=
  (phase_hasDerivAt C E t).deriv

/-- The stationary phase satisfies `iħ φ' = E φ`.

定态相位满足 `iħ φ' = E φ`。 -/
theorem phase_satisfies (E t : ℝ) :
    Complex.I * (reducedPlanck C : ℂ) * deriv (phase C E) t = (E : ℂ) * phase C E t := by
  rw [phase_time_deriv]
  have hħ : (↑(reducedPlanck C) : ℂ) ≠ 0 := by exact_mod_cast reducedPlanck_ne_zero C
  field_simp
  rw [Complex.I_sq]
  ring

theorem exp_neg_pi_I : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
  rw [show -(Real.pi : ℂ) * Complex.I = ((-Real.pi : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  rw [Complex.exp_ofReal_mul_I]
  simp [Real.cos_neg, Real.sin_neg]

/-- The phase is genuinely non-trivial: at time `πħ/E` it equals `-1`.

相位确实非平凡：在时刻 `πħ/E` 它等于 `-1`。 -/
theorem phase_pi (E : ℝ) (hE : E ≠ 0) :
    phase C E (Real.pi * reducedPlanck C / E) = -1 := by
  rw [← exp_neg_pi_I]
  unfold phase
  congr 1
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hħ : (↑(reducedPlanck C) : ℂ) ≠ 0 := by exact_mod_cast reducedPlanck_ne_zero C
  push_cast
  field_simp

theorem phase_pi_ne_one (E : ℝ) (hE : E ≠ 0) :
    phase C E (Real.pi * reducedPlanck C / E) ≠ 1 := by
  rw [phase_pi C E hE]
  norm_num

/-! ## Separation of variables -/

/-- The action of the spatial Hamiltonian commutes with multiplication by a
constant: `Ĥ(ψ·c) = (Ĥψ)·c`.

空间 Hamilton 量的作用与常数乘法交换：`Ĥ(ψ·c) = (Ĥψ)·c`。 -/
theorem spatialHamiltonian_smul (m : ℝ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    spatialHamiltonian C m V (fun y => ψ y * c) x = spatialHamiltonian C m V ψ x * c := by
  unfold spatialHamiltonian
  have h1 : deriv (fun y => deriv (fun z => ψ z * c) y) x = deriv (deriv ψ) x * c := by
    rw [deriv_mul_const_field']
    exact deriv_mul_const_field c
  rw [h1]
  ring

/-- The time derivative of a stationary state differentiates only the phase.

定态的时间导数只对相位求导。 -/
theorem deriv_stationary_time (E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) :
    deriv (fun s => stationaryWavefunction C E ψ x s) t = ψ x * deriv (phase C E) t := by
  simp [stationaryWavefunction, deriv_const_mul_field']

/-- **Separation of variables.** For a time-independent potential, the product
ansatz `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` solves the time-dependent Schrödinger equation
if and only if `ψ` solves the time-independent Schrödinger equation `Ĥψ = Eψ`.

**分离变量。** 对不含时势场，乘积形式 `Ψ(x,t) = ψ(x)e^{-iEt/ħ}` 满足含时
Schrödinger 方程当且仅当 `ψ` 满足定态 Schrödinger 方程 `Ĥψ = Eψ`。 -/
theorem tdse_iff_tise (m : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ : ℝ → ℂ) :
    SolvesTDSE C m V (stationaryWavefunction C E ψ) ↔ TISEEigen C m V ψ E := by
  constructor
  · intro h x
    have h0 := h x 0
    rw [deriv_stationary_time] at h0
    simp only [stationaryWavefunction, phase_zero, mul_one] at h0
    have hp : Complex.I * (reducedPlanck C : ℂ) * deriv (phase C E) 0 = (E : ℂ) := by
      simpa [phase_zero] using phase_satisfies C E 0
    calc
      spatialHamiltonian C m V ψ x
          = Complex.I * (reducedPlanck C : ℂ) * (ψ x * deriv (phase C E) 0) := h0.symm
      _ = ψ x * (Complex.I * (reducedPlanck C : ℂ) * deriv (phase C E) 0) := by ring
      _ = ψ x * (E : ℂ) := by rw [hp]
      _ = (E : ℂ) * ψ x := by ring
  · intro hE x t
    have hfac : spatialHamiltonian C m V (fun y => stationaryWavefunction C E ψ y t) x
        = spatialHamiltonian C m V ψ x * phase C E t :=
      spatialHamiltonian_smul C m V ψ (phase C E t) x
    rw [deriv_stationary_time, hfac, hE x]
    calc
      Complex.I * (reducedPlanck C : ℂ) * (ψ x * deriv (phase C E) t)
          = ψ x * (Complex.I * (reducedPlanck C : ℂ) * deriv (phase C E) t) := by ring
      _ = ψ x * ((E : ℂ) * phase C E t) := by rw [phase_satisfies C E t]
      _ = ((E : ℂ) * ψ x) * phase C E t := by ring

/-! ## Probability density -/

/-- For a stationary state the probability density is `|ψ(x)|²`.

对定态，概率密度为 `|ψ(x)|²`。 -/
theorem density_stationary (E : ℝ) (ψ : ℝ → ℂ) (x t : ℝ) :
    density (stationaryWavefunction C E ψ) x t = Complex.normSq (ψ x) := by
  unfold density stationaryWavefunction
  rw [Complex.normSq_mul, phase_normSq, mul_one]

/-- The probability density of a stationary state is independent of time.

定态的概率密度不随时间变化。 -/
theorem density_time_independent (E : ℝ) (ψ : ℝ → ℂ) (x t t' : ℝ) :
    density (stationaryWavefunction C E ψ) x t =
      density (stationaryWavefunction C E ψ) x t' := by
  rw [density_stationary, density_stationary]

/-! ## Admissibility and allowed energies -/

/-- Unpacking of the admissibility structure.

许可性结构的解包。 -/
theorem admissible_iff (bc : (ℝ → ℂ) → Prop) (ψ : ℝ → ℂ) :
    Admissible bc ψ ↔ SingleValued ψ ∧ Continuous ψ ∧
      MeasureTheory.Integrable (fun x : ℝ => ‖ψ x‖ ^ 2) ∧ bc ψ := by
  constructor
  · intro h
    exact ⟨h.single_valued, h.continuous, h.square_integrable, h.boundary⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-- **Allowed energies.** The allowed energies are precisely those `E` for which
an admissible eigenfunction with energy `E` exists.

**许可能量。** 许可能量恰为存在能量为 `E` 的许可本征函数的那些 `E`。 -/
theorem allowedEnergy_iff (m : ℝ) (V : ℝ → ℝ) (bc : (ℝ → ℂ) → Prop) (E : ℝ) :
    AllowedEnergy C m V bc E ↔
      ∃ ψ : ℝ → ℂ, Admissible bc ψ ∧ TISEEigen C m V ψ E ∧ ψ ≠ 0 :=
  Iff.rfl

/-- The constant unit state is not a free-particle eigenstate with non-zero
energy: the eigenvalue condition has content.

常数单位态不是非零能量的自由粒子本征态：本征值条件具有实质内容。 -/
theorem constant_not_eigen_free (m : ℝ) (E : ℝ) (hE : E ≠ 0) :
    ¬ TISEEigen C m (fun _ => 0) (fun _ => 1) E := by
  intro h
  have h0 := h 0
  simp [spatialHamiltonian] at h0
  exact hE (Complex.ofReal_eq_zero.mp h0.symm)

/-! ## Free-particle stationary states and a non-stationary superposition -/

/-- The free plane wave `e^{ikx}`.

自由平面波 `e^{ikx}`。 -/
def freeWave (k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (↑x : ℂ))

/-- The free-particle energy `ħ²k²/(2m)` of the plane wave `e^{ikx}`.

平面波 `e^{ikx}` 的自由粒子能量 `ħ²k²/(2m)`。 -/
def freeEnergy (C : ChemLean.Kernel.PhysicalConstants) (m k : ℝ) : ℝ :=
  (reducedPlanck C) ^ 2 * k ^ 2 / (2 * m)

/-- The superposition of the constant state (energy `0`) and the free plane
wave `e^{ikx}` (energy `ħ²k²/(2m)`), used to exhibit a non-stationary
superposition.

常数态（能量 `0`）与自由平面波 `e^{ikx}`（能量 `ħ²k²/(2m)`）的叠加，用于展示
非定态叠加。 -/
def freeSuperposition (C : ChemLean.Kernel.PhysicalConstants) (m k : ℝ) : ℝ → ℝ → ℂ :=
  fun x t =>
    stationaryWavefunction C 0 (fun _ => 1) x t +
      stationaryWavefunction C (freeEnergy C m k) (freeWave k) x t

theorem freeEnergy_pos (m k : ℝ) (hm : 0 < m) (hk : k ≠ 0) :
    0 < freeEnergy C m k := by
  unfold freeEnergy
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hnum : 0 < (reducedPlanck C) ^ 2 * k ^ 2 :=
    mul_pos (pow_pos (reducedPlanck_pos C) 2) hk2
  have hden : 0 < 2 * m := by positivity
  exact div_pos hnum hden

theorem freeWave_hasDerivAt (k : ℝ) (x : ℝ) :
    HasDerivAt (freeWave k) (freeWave k x * (Complex.I * (k : ℂ))) x := by
  have h0 : HasDerivAt (fun s : ℝ => (↑s : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ => (Complex.I * (k : ℂ)) * (↑s : ℂ))
      ((Complex.I * (k : ℂ)) * 1) x := h0.const_mul _
  have h2 := h1.cexp
  unfold freeWave
  convert h2 using 1
  ring

theorem freeWave_deriv (k : ℝ) :
    deriv (freeWave k) = fun x => freeWave k x * (Complex.I * (k : ℂ)) := by
  funext x
  exact (freeWave_hasDerivAt k x).deriv

theorem freeWave_second_deriv (k : ℝ) (x : ℝ) :
    deriv (deriv (freeWave k)) x = freeWave k x * (↑(-(k ^ 2)) : ℂ) := by
  rw [freeWave_deriv]
  rw [deriv_mul_const_field]
  rw [freeWave_deriv]
  calc
    freeWave k x * (Complex.I * ↑k) * (Complex.I * ↑k)
        = freeWave k x * (Complex.I * Complex.I) * ((↑k : ℂ) * (↑k : ℂ)) := by ring
    _ = freeWave k x * (-1) * ((↑k : ℂ) * (↑k : ℂ)) := by rw [Complex.I_mul_I]
    _ = freeWave k x * (↑(-(k ^ 2)) : ℂ) := by push_cast; ring

/-- The free plane wave `e^{ikx}` is an eigenfunction of the free Hamiltonian with
energy `ħ²k²/(2m)`.

自由平面波 `e^{ikx}` 是自由 Hamilton 量能量为 `ħ²k²/(2m)` 的本征函数。 -/
theorem freeWave_eigen (m k : ℝ) (hm : m ≠ 0) :
    TISEEigen C m (fun _ => 0) (freeWave k) (freeEnergy C m k) := by
  intro x
  unfold spatialHamiltonian
  rw [freeWave_second_deriv]
  have hcoef : kineticCoefficient C m * (-(k ^ 2)) = freeEnergy C m k := by
    unfold kineticCoefficient freeEnergy
    field_simp
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  calc
    (kineticCoefficient C m : ℂ) * (freeWave k x * (↑(-(k ^ 2)) : ℂ))
        = (↑(kineticCoefficient C m * (-(k ^ 2))) : ℂ) * freeWave k x := by
      push_cast
      ring
    _ = (freeEnergy C m k : ℂ) * freeWave k x := by rw [hcoef]

theorem constant_eigen_free (m : ℝ) :
    TISEEigen C m (fun _ => 0) (fun _ => 1) 0 := by
  intro x
  simp [spatialHamiltonian]

theorem freeWave_ne_zero (k : ℝ) : freeWave k ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [freeWave] at h0

/-- The free plane wave is a genuine (non-zero) eigenfunction of the free
Hamiltonian with energy `ħ²k²/(2m)`.

自由平面波是自由 Hamilton 量能量为 `ħ²k²/(2m)` 的真正（非零）本征函数。 -/
theorem freeWave_eigenfunction (m k : ℝ) (hm : m ≠ 0) :
    Eigenfunction C m (fun _ => 0) (freeWave k) (freeEnergy C m k) :=
  ⟨freeWave_eigen C m k hm, freeWave_ne_zero k⟩

theorem freeSuperposition_zero (m k t : ℝ) :
    freeSuperposition C m k 0 t = 1 + phase C (freeEnergy C m k) t := by
  simp [freeSuperposition, stationaryWavefunction, freeWave, phase]

theorem freeSuperposition_density_zero (m k : ℝ) :
    density (freeSuperposition C m k) 0 0 = 4 := by
  rw [density, freeSuperposition_zero]
  simp [phase]
  norm_num

theorem freeSuperposition_density_pi (m k : ℝ) (hm : 0 < m) (hk : k ≠ 0) :
    density (freeSuperposition C m k) 0
      (Real.pi * reducedPlanck C / freeEnergy C m k) = 0 := by
  have hE : freeEnergy C m k ≠ 0 := ne_of_gt (freeEnergy_pos C m k hm hk)
  rw [density, freeSuperposition_zero, phase_pi C (freeEnergy C m k) hE]
  norm_num

/-- **A superposition of stationary states need not be stationary.** For the free
Hamiltonian, no single stationary state can reproduce the superposition of the
plane wave `e^{ikx}` and the constant state.

**定态的叠加不必是定态。** 对自由 Hamilton 量，没有任何单个定态能重现平面波
`e^{ikx}` 与常数态的叠加。 -/
theorem superposition_not_stationary (m k : ℝ) (hm : 0 < m) (hk : k ≠ 0) :
    ¬ ∃ (E : ℝ) (ψ : ℝ → ℂ),
      ∀ x t, freeSuperposition C m k x t = stationaryWavefunction C E ψ x t := by
  rintro ⟨E, ψ, hEq⟩
  have h0 : density (stationaryWavefunction C E ψ) 0 0 = 4 := by
    rw [density, ← hEq 0 0]
    exact freeSuperposition_density_zero C m k
  have hpi : density (stationaryWavefunction C E ψ) 0
      (Real.pi * reducedPlanck C / freeEnergy C m k) = 0 := by
    rw [density, ← hEq 0 (Real.pi * reducedPlanck C / freeEnergy C m k)]
    exact freeSuperposition_density_pi C m k hm hk
  rw [density_stationary] at h0 hpi
  linarith

end TISE
