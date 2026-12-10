/-
  Theory TH-000158 — Quantum Harmonic Oscillator and Ladder Operators
  Statements module: the theory card's assertions as machine-checked theorems.

  理论卡 TH-000158 —— 量子谐振子与升降算符，陈述模块：理论卡断言作为机器
  可检验定理。

  Mapping from the card to Lean declarations:

  * `[a_-,a_+] = 1` → `card_ladder_commutator`.
  * `H = ħω(a_+ a_- + 1/2)` → `card_hamiltonian_decomposition`;
    `a_+ a_- = N` → `numberOp_eq_raise_lower`.
  * `E_v = (v + 1/2) ħω` → `card_energy_formula`.
  * `E_{v+1} - E_v = ħω` → `card_energy_spacing`.
  * `E_0 = ħω/2` and `E_0 > 0` → `card_zero_point_energy`,
    `card_zero_point_energy_pos`.
  * Every nonzero eigenstate has energy `E_v` → `card_spectrum_complete`.
  * `a_- ψ_0 = 0` terminates the ladder and excludes lower energy →
    `card_ladder_terminates`, `card_no_lower_state`.
  * `a_- ψ_{v+1} = √(v+1) ψ_v` → `card_lowering_action`.
  * `a_+ ψ_v = √(v+1) ψ_{v+1}` → `card_raising_action`.
  * `[x,p] = iħ` for the ladder-built canonical pair → `card_canonical_commutator`.
  * `a_± = (2ħmω)^(-1/2)(∓ i p + mω x)` → `card_aMinus_formula`,
    `card_aPlus_formula`.
  * Gaussian–Hermite form `ψ_v = N_v H_v(√α x) exp(-αx²/2)` →
    `card_gaussianHermite_form`, with the `v=0` Gaussian as
    `card_gaussianHermite_ground`.

  与理论卡的映射：

  * `[a_-,a_+] = 1` → `card_ladder_commutator`。
  * `H = ħω(a_+ a_- + 1/2)` → `card_hamiltonian_decomposition`；
    `a_+ a_- = N` → `numberOp_eq_raise_lower`。
  * `E_v = (v + 1/2) ħω` → `card_energy_formula`。
  * `E_{v+1} - E_v = ħω` → `card_energy_spacing`。
  * `E_0 = ħω/2` 且 `E_0 > 0` → `card_zero_point_energy`、
    `card_zero_point_energy_pos`。
  * 任意非零本征态的能量为某个 `E_v` → `card_spectrum_complete`。
  * `a_- ψ_0 = 0` 终止阶梯并排除更低能态 → `card_ladder_terminates`、
    `card_no_lower_state`。
  * `a_- ψ_{v+1} = √(v+1) ψ_v` → `card_lowering_action`。
  * `a_+ ψ_v = √(v+1) ψ_{v+1}` → `card_raising_action`。
  * 升降算符构造的正则对满足 `[x,p] = iħ` → `card_canonical_commutator`。
  * `a_± = (2ħmω)^(-1/2)(∓ i p + mω x)` → `card_aMinus_formula`、
    `card_aPlus_formula`。
  * Gaussian–Hermite 形式 `ψ_v = N_v H_v(√α x) exp(-αx²/2)` →
    `card_gaussianHermite_form`，其中 `v=0` 的高斯形式为
    `card_gaussianHermite_ground`。
-/
import Proofs

namespace HOE

/-! ### 1. Canonical ladder algebra and Hamiltonian -/

/-- **Canonical commutator.**  `a_- a_+ - a_+ a_- = 1`.

**正则对易子。** `a_- a_+ - a_+ a_- = 1`。 -/
theorem card_ladder_commutator (ψ : State) :
    lowering (raising ψ) - raising (lowering ψ) = ψ :=
  commutator_lowering_raising ψ

/-- **Number operator.**  `a_+ a_- = N` on coefficient states.

**数算符。** 在系数状态上 `a_+ a_- = N`。 -/
theorem card_number_operator (ψ : State) : numberOp ψ = raising (lowering ψ) :=
  numberOp_eq_raise_lower ψ

/-- **Hamiltonian decomposition.**  `H = ħω(a_+ a_- + 1/2)`.

**哈密顿量分解。** `H = ħω(a_+ a_- + 1/2)`。 -/
theorem card_hamiltonian_decomposition (hbarOmega : ℝ) (ψ : State) :
    hamiltonian hbarOmega ψ = hamiltonianFromLadder hbarOmega ψ :=
  hamiltonian_eq_ladder hbarOmega ψ

/-! ### 2. Spectrum, spacing, and zero-point energy -/

/-- **Energy eigenvalues.**  The number basis satisfies
`H ψ_v = E_v ψ_v` with `E_v = (v + 1/2) ħω`.

**能量本征值。** 数基满足 `H ψ_v = E_v ψ_v`，其中
`E_v = (v + 1/2) ħω`。 -/
theorem card_energy_formula (hbarOmega : ℝ) (v : ℕ) :
    hamiltonian hbarOmega (basis v) =
      fun n => (energy hbarOmega v : ℂ) * basis v n :=
  hamiltonian_basis hbarOmega v

/-- **Equal spacing.**  `E_{v+1} - E_v = ħω`.

**等间距。** `E_{v+1} - E_v = ħω`。 -/
theorem card_energy_spacing (hbarOmega : ℝ) (v : ℕ) :
    energy hbarOmega (v + 1) - energy hbarOmega v = hbarOmega :=
  energy_spacing hbarOmega v

/-- **Zero-point energy.**  `E_0 = ħω/2`.

**零点能。** `E_0 = ħω/2`。 -/
theorem card_zero_point_energy (hbarOmega : ℝ) :
    energy hbarOmega 0 = hbarOmega / 2 :=
  ground_energy hbarOmega

/-- **Nonzero zero-point energy.**  For `ħω > 0`, `E_0 > 0`.

**非零零点能。** 当 `ħω > 0` 时 `E_0 > 0`。 -/
theorem card_zero_point_energy_pos (hbarOmega : ℝ) (hpos : 0 < hbarOmega) :
    0 < energy hbarOmega 0 :=
  ground_energy_pos hbarOmega hpos

/-- **Complete ladder spectrum.**  Every nonzero eigenstate in the number
representation has energy `E_v` for some `v`.

**完整阶梯能谱。** 数表示中每个非零本征态的能量都是某个 `E_v`。 -/
theorem card_spectrum_complete (hbarOmega : ℝ) (ψ : State) (hψ : ψ ≠ 0)
    (E : ℝ) (heig : hamiltonian hbarOmega ψ = fun n => (E : ℂ) * ψ n) :
    ∃ v : ℕ, E = energy hbarOmega v :=
  spectrum_eq_energy hbarOmega ψ hψ E heig

/-- **No lower state.**  Every eigenstate has energy at least `E_0`.

**无更低能态。** 每个本征态的能量至少为 `E_0`。 -/
theorem card_no_lower_energy (hbarOmega : ℝ) (h0 : 0 ≤ hbarOmega) (ψ : State)
    (hψ : ψ ≠ 0) (E : ℝ)
    (heig : hamiltonian hbarOmega ψ = fun n => (E : ℂ) * ψ n) :
    energy hbarOmega 0 ≤ E :=
  spectrum_ge_ground hbarOmega h0 ψ hψ E heig

/-! ### 3. Ladder action on eigenstates -/

/-- **Lowering action.**  `a_- ψ_{v+1} = √(v+1) ψ_v`.

**降算符作用。** `a_- ψ_{v+1} = √(v+1) ψ_v`。 -/
theorem card_lowering_action (v : ℕ) :
    lowering (basis (v + 1)) = fun n => (sqrtNat (v + 1) : ℂ) * basis v n :=
  lowering_basis_succ v

/-- **Raising action.**  `a_+ ψ_v = √(v+1) ψ_{v+1}`.

**升算符作用。** `a_+ ψ_v = √(v+1) ψ_{v+1}`。 -/
theorem card_raising_action (v : ℕ) :
    raising (basis v) = fun n => (sqrtNat (v + 1) : ℂ) * basis (v + 1) n :=
  raising_basis v

/-- **Ladder termination.**  `a_- ψ_0 = 0`.

**阶梯终止。** `a_- ψ_0 = 0`。 -/
theorem card_ladder_terminates : lowering (basis 0) = 0 :=
  lowering_basis_zero

/-- **No state below the ground level.**  If `a_- ψ = 0` and `ψ ≠ 0` is an
eigenstate, its eigenvalue is exactly `E_0`.

**基态以下无态。** 若 `a_- ψ = 0` 且 `ψ ≠ 0` 是本征态，则本征值恰为 `E_0`。 -/
theorem card_no_lower_state (hbarOmega : ℝ) (ψ : State) (hψ : ψ ≠ 0) (E : ℝ)
    (hzero : lowering ψ = 0)
    (heig : hamiltonian hbarOmega ψ = fun n => (E : ℂ) * ψ n) :
    E = energy hbarOmega 0 :=
  energy_eq_ground_of_lowering_eq_zero hbarOmega ψ hψ E hzero heig

/-! ### 4. Canonical `x,p` and the card's `a_±` -/

/-- **Canonical commutator.**  The ladder-built `x,p` satisfy `[x,p] = iħ`.

**正则对易子。** 由升降算符构造的 `x,p` 满足 `[x,p] = iħ`。 -/
theorem card_canonical_commutator (M : OscillatorModel) (ψ : State) :
    xOp (xScale M.m M.omega (hbar M))
        (pOp (pScale M.m M.omega (hbar M)) ψ) -
      pOp (pScale M.m M.omega (hbar M))
        (xOp (xScale M.m M.omega (hbar M)) ψ) =
      fun n => (hbar M : ℂ) * Complex.I * ψ n :=
  canonical_commutator M ψ

/-- **Annihilation formula.**  The card's
`(2ħmω)^(-1/2)(mω x + i p)` is the lowering operator.

**湮灭公式。** 理论卡的 `(2ħmω)^(-1/2)(mω x + i p)` 即降算符。 -/
theorem card_aMinus_formula (M : OscillatorModel) (ψ : State) :
    aMinusFromXP M.m M.omega (hbar M) ψ = lowering ψ :=
  model_aMinus_eq_lowering M ψ

/-- **Creation formula.**  The card's
`(2ħmω)^(-1/2)(mω x - i p)` is the raising operator.

**产生公式。** 理论卡的 `(2ħmω)^(-1/2)(mω x - i p)` 即升算符。 -/
theorem card_aPlus_formula (M : OscillatorModel) (ψ : State) :
    aPlusFromXP M.m M.omega (hbar M) ψ = raising ψ :=
  model_aPlus_eq_raising M ψ

/-! ### 5. Gaussian–Hermite wavefunctions -/

/-- **Gaussian–Hermite form.**  The definition has exactly the card's
`ψ_v(x) = N_v H_v(√α x) exp(-αx²/2)`.

**Gaussian–Hermite 形式。** 定义恰为理论卡的
`ψ_v(x) = N_v H_v(√α x) exp(-αx²/2)`。 -/
theorem card_gaussianHermite_form (alp : ℝ) (N : ℕ → ℝ) (v : ℕ) (x : ℝ) :
    gaussianHermite alp N v x =
      N v * physicistsHermite v (Real.sqrt alp * x) *
        Real.exp (-alp * x ^ 2 / 2) :=
  rfl

/-- **Ground Gaussian.**  At `v=0`,
`ψ_0(x) = N_0 exp(-αx²/2)`.

**基态高斯。** 当 `v=0` 时，`ψ_0(x) = N_0 exp(-αx²/2)`。 -/
theorem card_gaussianHermite_ground (alp : ℝ) (N : ℕ → ℝ) (x : ℝ) :
    gaussianHermite alp N 0 x = N 0 * Real.exp (-alp * x ^ 2 / 2) :=
  gaussianHermite_zero alp N x

/-- **Positive ground Gaussian.**  For `N_0 > 0`, the `v=0` wavefunction is
positive at every `x`.

**正基态高斯。** 当 `N_0 > 0` 时，`v=0` 波函数在每点为正。 -/
theorem card_gaussianHermite_ground_pos (alp : ℝ) (N : ℕ → ℝ) (hN : 0 < N 0)
    (x : ℝ) : 0 < gaussianHermite alp N 0 x :=
  gaussianHermite_zero_pos alp N hN x

end HOE
