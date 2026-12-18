import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic

/-!
Interface copy of right theory TH-000158 (version 1, submission sub_fa767e8fd382bb71ed531390).
Declarations and signatures are unchanged.
-/
/-
  Theory TH-000158 — Quantum Harmonic Oscillator and Ladder Operators
  Definitions module.

  Theory card (Chinese): 量子谐振子具有等间距能级和非零零点能。升降算符仅利用
  正则代数即可生成全部能谱和本征函数，而无需直接求解微分方程。对
  `V(x)=1/2 m ω² x²`，定义
  `a_± = (2 ħ m ω)^(-1/2) (∓ i p + m ω x)`，则
  `[a_-,a_+] = 1`、`H = ħω(a_+ a_- + 1/2)`，能谱为
  `E_v = (v + 1/2) ħω`，且 `a_- ψ_v = √v ψ_{v-1}`、
  `a_+ ψ_v = √(v+1) ψ_{v+1}`、`a_- ψ_0 = 0`。本征函数为
  `ψ_v(x) = N_v H_v(√α x) exp(-α x²/2)`，其中 `α = mω/ħ`。

  Theory card (English): The quantum harmonic oscillator has equally spaced
  levels and nonzero zero-point energy.  For `V(x)=1/2 m ω² x²`, the ladder
  operators `a_± = (2 ħ m ω)^(-1/2) (∓ i p + m ω x)` satisfy
  `[a_-,a_+] = 1` and `H = ħω(a_+ a_- + 1/2)`.  Hence
  `E_v = (v + 1/2) ħω`, `E_0 = ħω/2`, and the spacing is `ħω`.  On normalized
  eigenstates, `a_- ψ_v = √v ψ_{v-1}`, `a_+ ψ_v = √(v+1) ψ_{v+1}`, and
  `a_- ψ_0 = 0` terminates the ladder.  The wavefunctions have the
  Gaussian–Hermite form `ψ_v(x) = N_v H_v(√α x) exp(-α x²/2)`, `α = mω/ħ`.

  Formal model.  The ladder algebra is represented on coefficient sequences
  `State := ℕ → ℂ` with respect to the number basis `basis v`.  The operators
  `lowering` and `raising` are the exact shifts
  `(lowering ψ) n = √(n+1) ψ(n+1)` and
  `(raising ψ) n = √n ψ(n-1)` (zero at `n=0`).  This representation makes the
  canonical algebra `[a_-,a_+] = 1` and the number operator
  `a_+ a_-` explicit and computable, without invoking any differential
  equation.  The translation from the position/momentum operators `x,p` to
  these shifts is supplied by `xScale`, `pScale`, `xOp`, `pOp`,
  `aMinusFromXP`, and `aPlusFromXP`; the canonical commutator is proved in
  `Proofs/Wave.lean`.

  Units.  Energies are real numbers in coherent units; `ħ` is the reduced
  Planck constant `h/(2π)` built from the kernel `PhysicalConstants.h`, and
  `ω` is an angular frequency.  The product `ħω` is an energy.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace HOE
open ChemLean.Kernel

noncomputable section

/-! ### Number-basis state space and ladder shifts -/

/-- Coefficient state space `ℕ → ℂ` in the number basis.

数基下的系数状态空间 `ℕ → ℂ`。 -/
abbrev State := ℕ → ℂ

/-- The `v`-th number-basis vector: coefficient one at `v`, zero elsewhere.

第 `v` 个数基向量：在 `v` 处系数为 1，其余为 0。 -/
def basis (v : ℕ) : State := fun n => if n = v then 1 else 0

/-- Real square root of a natural number, coerced to `ℂ` when used as a ladder
matrix element. -/
def sqrtNat (n : ℕ) : ℝ := Real.sqrt (n : ℝ)

/-- Annihilation (`a_-`) as the lowering shift on coefficients.

湮灭算符 `a_-`，在系数上表现为降指标移位。 -/
def lowering (ψ : State) : State := fun n => (sqrtNat (n + 1) : ℂ) * ψ (n + 1)

/-- Creation (`a_+`) as the raising shift on coefficients.

产生算符 `a_+`，在系数上表现为升指标移位。 -/
def raising (ψ : State) : State :=
  fun n => if n = 0 then 0 else (sqrtNat n : ℂ) * ψ (n - 1)

/-- Number operator `N = a_+ a_-`, diagonal on the number basis.

数算符 `N = a_+ a_-`，在数基上对角。 -/
def numberOp (ψ : State) : State := fun n => (n : ℂ) * ψ n

/-! ### Energies and Hamiltonian from the ladder -/

/-- Harmonic-oscillator energy `E_v = (v + 1/2) ħω`.

谐振子能量 `E_v = (v + 1/2) ħω`。 -/
def energy (hbarOmega : ℝ) (v : ℕ) : ℝ := ((v : ℝ) + 1/2) * hbarOmega

/-- Diagonal Hamiltonian with eigenvalues `E_v`.

对角的哈密顿量，本征值为 `E_v`。 -/
def hamiltonian (hbarOmega : ℝ) (ψ : State) : State :=
  fun n => (hbarOmega : ℂ) * ((n : ℂ) + 1/2) * ψ n

/-- The card form `H = ħω(a_+ a_- + 1/2)` evaluated on coefficients.

理论卡形式 `H = ħω(a_+ a_- + 1/2)` 在系数上的作用。 -/
def hamiltonianFromLadder (hbarOmega : ℝ) (ψ : State) : State :=
  fun n => (hbarOmega : ℂ) * (raising (lowering ψ) n + (1/2 : ℂ) * ψ n)

/-! ### Position, momentum, and the card's `a_±` formula -/

/-- Position scale `x = √(ħ/(2mω)) (a_- + a_+)`.

位置标度 `x = √(ħ/(2mω)) (a_- + a_+)`。 -/
def xScale (m omega hbar : ℝ) : ℝ :=
  Real.sqrt (hbar / (2 * m * omega))

/-- Momentum scale `p = i √(ħmω/2) (a_+ - a_-)`.

动量标度 `p = i √(ħmω/2) (a_+ - a_-)`。 -/
def pScale (m omega hbar : ℝ) : ℝ :=
  Real.sqrt (hbar * m * omega / 2)

/-- Position operator in the number representation.

数表示下的位置算符。 -/
def xOp (c : ℝ) (ψ : State) : State :=
  fun n => (c : ℂ) * (lowering ψ n + raising ψ n)

/-- Momentum operator in the number representation.

数表示下的动量算符。 -/
def pOp (d : ℝ) (ψ : State) : State :=
  fun n => (d : ℂ) * Complex.I * (raising ψ n - lowering ψ n)

/-- The card's annihilation combination
`(2ħmω)^(-1/2)(mω x + i p)`, before identifying it with `lowering`.

理论卡中的湮灭组合 `(2ħmω)^(-1/2)(mω x + i p)`，尚未与 `lowering` 认同。 -/
def aMinusFromXP (m omega hbar : ℝ) (ψ : State) : State :=
  fun n => ((Real.sqrt (2 * hbar * m * omega) : ℝ) : ℂ)⁻¹ *
    ((m * omega : ℂ) * xOp (xScale m omega hbar) ψ n +
      Complex.I * pOp (pScale m omega hbar) ψ n)

/-- The card's creation combination
`(2ħmω)^(-1/2)(mω x - i p)`, before identifying it with `raising`.

理论卡中的产生组合 `(2ħmω)^(-1/2)(mω x - i p)`，尚未与 `raising` 认同。 -/
def aPlusFromXP (m omega hbar : ℝ) (ψ : State) : State :=
  fun n => ((Real.sqrt (2 * hbar * m * omega) : ℝ) : ℂ)⁻¹ *
    ((m * omega : ℂ) * xOp (xScale m omega hbar) ψ n -
      Complex.I * pOp (pScale m omega hbar) ψ n)

/-! ### Physical model and Gaussian–Hermite wavefunctions -/

/-- The physical harmonic-oscillator parameters: positive mass and angular
frequency, together with the kernel physical constants supplying `h`.

物理谐振子参数：正质量、正角频率，以及提供 `h` 的 kernel 物理常数。 -/
structure OscillatorModel where
  constants : PhysicalConstants
  m : ℝ
  omega : ℝ
  m_pos : 0 < m
  omega_pos : 0 < omega

/-- Reduced Planck constant `ħ = h/(2π)` derived from the kernel `h`.

由 kernel 的 `h` 导出的约化 Planck 常数 `ħ = h/(2π)`。 -/
def hbar (M : OscillatorModel) : ℝ := M.constants.h / (2 * Real.pi)

/-- Gaussian width parameter `α = mω/ħ`.

高斯宽度参数 `α = mω/ħ`。 -/
def alpha (M : OscillatorModel) : ℝ := M.m * M.omega / hbar M

/-- Physicists' Hermite polynomial `H_v`, obtained from Mathlib's probabilists'
`hermite` by `H_v(x) = 2^(v/2) He_v(√2 x)`.

物理学家 Hermite 多项式 `H_v`，由 Mathlib 的概率论归一化 `hermite` 通过
`H_v(x) = 2^(v/2) He_v(√2 x)` 得到。 -/
def physicistsHermite (v : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ v) *
    ((Polynomial.hermite v).map (Int.castRingHom ℝ)).eval (Real.sqrt 2 * x)

/-- Gaussian–Hermite wavefunction
`ψ_v(x) = N_v H_v(√α x) exp(-α x²/2)`.

Gaussian–Hermite 本征函数 `ψ_v(x) = N_v H_v(√α x) exp(-α x²/2)`。 -/
def gaussianHermite (alp : ℝ) (N : ℕ → ℝ) (v : ℕ) (x : ℝ) : ℝ :=
  N v * physicistsHermite v (Real.sqrt alp * x) * Real.exp (-alp * x ^ 2 / 2)

end
end HOE

/-
  Theory TH-000158 — Quantum Harmonic Oscillator and Ladder Operators
  Core proof module: ladder algebra, number operator, and spectrum.

  理论卡 TH-000158 —— 量子谐振子与升降算符，核心证明模块：升降代数、
  数算符与能谱。

  Main formalized assertions of the card:

  * `commutator_lowering_raising`: `[a_-, a_+] = 1` on every coefficient
    state (the card's canonical algebra).
  * `hamiltonian_eq_ladder`: `H = ħω(a_+ a_- + 1/2)` (the card's Hamiltonian
    decomposition); `numberOp_eq_raise_lower` identifies `a_+ a_-` with the
    diagonal number operator.
  * `hamiltonian_basis`: `H basis_v = E_v basis_v` with
    `E_v = (v + 1/2) ħω`.
  * `energy_spacing`: `E_{v+1} - E_v = ħω`.
  * `ground_energy`: `E_0 = ħω/2`, with `ground_energy_pos` for positive
    `ħω`.
  * `spectrum_eq_energy`: every nonzero eigenstate in this representation
    has an eigenvalue `E_v`; consequently `spectrum_ge_ground` excludes
    energies below `E_0`.
  * `lowering_basis_succ`, `raising_basis`: the normalized ladder actions
    `a_- ψ_{v+1} = √(v+1) ψ_v` and `a_+ ψ_v = √(v+1) ψ_{v+1}`.
  * `lowering_basis_zero`: `a_- ψ_0 = 0`.
  * `energy_eq_ground_of_lowering_eq_zero`: if `a_- ψ = 0` and `ψ ≠ 0` is an
    eigenstate, then its energy is exactly `E_0`; no lower state exists.
-/

namespace HOE
open ChemLean.Kernel

noncomputable section

/-! ### Basic number-basis lemmas -/

/-- Value of the number basis vector at its own index.

数基向量在自身指标处的值。 -/
@[simp] theorem basis_self (v : ℕ) : basis v v = 1 := by
  simp [basis]

/-- Value of a number basis vector away from its index.

数基向量在异于自身指标处的值。 -/
theorem basis_of_ne {v n : ℕ} (h : n ≠ v) : basis v n = 0 := by
  simp [basis, h]

/-- `√n · √n = n` in `ℂ`.

`√n · √n = n`（在 `ℂ` 中）。 -/
lemma sqrtNat_sq (n : ℕ) : (sqrtNat n : ℂ) * (sqrtNat n : ℂ) = (n : ℂ) := by
  unfold sqrtNat
  rw [← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by positivity)]
  norm_num

/-! ### Number operator and canonical commutator -/

/-- `N = a_+ a_-` on coefficients.  This is the algebraic identity from the
card's definition of the number operator.

系数上的 `N = a_+ a_-`；这是理论卡数算符定义的代数恒等式。 -/
theorem numberOp_eq_raise_lower (ψ : State) : numberOp ψ = raising (lowering ψ) := by
  funext n
  cases n with
  | zero => simp [numberOp, raising]
  | succ k =>
      simp only [numberOp, raising, Nat.succ_ne_zero, ite_false]
      rw [Nat.succ_sub_one]
      simp only [lowering]
      rw [← mul_assoc, sqrtNat_sq]

/-- The canonical ladder commutator `[a_-, a_+] = a_- a_+ - a_+ a_- = 1`.

正则升降对易子 `[a_-, a_+] = a_- a_+ - a_+ a_- = 1`。 -/
theorem commutator_lowering_raising (ψ : State) :
    lowering (raising ψ) - raising (lowering ψ) = ψ := by
  funext n
  cases n with
  | zero =>
      simp only [Pi.sub_apply, lowering, raising, Nat.succ_ne_zero, ite_false]
      rw [← mul_assoc, sqrtNat_sq]
      norm_num
  | succ k =>
      simp only [Pi.sub_apply, lowering, raising, Nat.succ_ne_zero, ite_false,
        Nat.succ_sub_one]
      have h1 : (sqrtNat (k + 1 + 1) : ℂ) *
          ((sqrtNat (k + 1 + 1) : ℂ) * ψ (k + 1)) =
          ((k + 1 + 1 : ℕ) : ℂ) * ψ (k + 1) := by
        rw [← mul_assoc, sqrtNat_sq]
      have h2 : (sqrtNat (k + 1) : ℂ) *
          ((sqrtNat (k + 1) : ℂ) * ψ (k + 1)) =
          ((k + 1 : ℕ) : ℂ) * ψ (k + 1) := by
        rw [← mul_assoc, sqrtNat_sq]
      rw [h1, h2]
      rw [← sub_mul]
      norm_num

/-! ### Hamiltonian decomposition and spectrum -/

/-- `H = ħω(a_+ a_- + 1/2)` in the number representation.

数表示下的 `H = ħω(a_+ a_- + 1/2)`。 -/
theorem hamiltonian_eq_ladder (hbarOmega : ℝ) (ψ : State) :
    hamiltonian hbarOmega ψ = hamiltonianFromLadder hbarOmega ψ := by
  funext n
  have hN := congrFun (numberOp_eq_raise_lower ψ) n
  simp only [hamiltonian, hamiltonianFromLadder, numberOp] at hN ⊢
  rw [← hN]
  ring

/-- The number basis is an eigenbasis with eigenvalue `E_v`.

数基是特征值为 `E_v` 的本征基。 -/
theorem hamiltonian_basis (hbarOmega : ℝ) (v : ℕ) :
    hamiltonian hbarOmega (basis v) =
      fun n => (energy hbarOmega v : ℂ) * basis v n := by
  funext n
  by_cases h : n = v
  · subst h
    simp [hamiltonian, energy, basis]
    ring
  · simp [hamiltonian, energy, basis, h]

/-- The level spacing is exactly `ħω`.

能级间距恰为 `ħω`。 -/
theorem energy_spacing (hbarOmega : ℝ) (v : ℕ) :
    energy hbarOmega (v + 1) - energy hbarOmega v = hbarOmega := by
  unfold energy
  push_cast
  ring

/-- The zero-point energy is `ħω/2`.

零点能为 `ħω/2`。 -/
theorem ground_energy (hbarOmega : ℝ) : energy hbarOmega 0 = hbarOmega / 2 := by
  unfold energy
  ring

/-- Energies are nonnegative when `ħω` is nonnegative.

当 `ħω` 非负时，各能级非负。 -/
theorem energy_nonneg_of_nonneg (hbarOmega : ℝ) (h0 : 0 ≤ hbarOmega) (v : ℕ) :
    0 ≤ energy hbarOmega v := by
  unfold energy
  positivity

/-- The ground level is the lowest level.

基态是能量最低的能级。 -/
theorem ground_energy_le (hbarOmega : ℝ) (h0 : 0 ≤ hbarOmega) (v : ℕ) :
    energy hbarOmega 0 ≤ energy hbarOmega v := by
  unfold energy
  have hv : (0 : ℝ) ≤ (v : ℝ) := by positivity
  nlinarith

/-- For positive `ħω`, the zero-point energy is strictly positive.

当 `ħω > 0` 时，零点能严格为正。 -/
theorem ground_energy_pos (hbarOmega : ℝ) (hpos : 0 < hbarOmega) :
    0 < energy hbarOmega 0 := by
  rw [ground_energy]
  positivity

/-- For positive `ħω`, adjacent levels are strictly increasing.

当 `ħω > 0` 时，相邻能级严格递增。 -/
theorem energy_lt_succ (hbarOmega : ℝ) (hpos : 0 < hbarOmega) (v : ℕ) :
    energy hbarOmega v < energy hbarOmega (v + 1) := by
  have h := energy_spacing hbarOmega v
  linarith

/-- The kernel `SpectralModel` instantiated by the harmonic-oscillator ladder.

由谐振子能级实例化的 kernel `SpectralModel`。 -/
def spectralModel (hbarOmega : ℝ) (h0 : 0 ≤ hbarOmega) : SpectralModel where
  energy := energy hbarOmega
  ground_le := ground_energy_le hbarOmega h0

/-- Every nonzero eigenstate of the ladder Hamiltonian has one of the card's
energies `E_v`.  The proof extracts a nonzero coefficient and cancels it.

升降哈密顿量的任意非零本征态，其本征值必为理论卡中的某个 `E_v`。证明通过
取一个非零系数并约去它完成。 -/
theorem spectrum_eq_energy (hbarOmega : ℝ) (ψ : State) (hψ : ψ ≠ 0) (E : ℝ)
    (heig : hamiltonian hbarOmega ψ = fun n => (E : ℂ) * ψ n) :
    ∃ v : ℕ, E = energy hbarOmega v := by
  have hex : ∃ k : ℕ, ψ k ≠ 0 := by
    by_contra h
    have hzero : ∀ k, ψ k = 0 := by
      intro k
      by_contra hk
      exact h ⟨k, hk⟩
    exact hψ (funext hzero)
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_⟩
  have hk_eq := congrFun heig k
  have hck : (hbarOmega : ℂ) * ((k : ℂ) + 1/2) * ψ k = (E : ℂ) * ψ k := by
    simpa [hamiltonian] using hk_eq
  have hcancel : (hbarOmega : ℂ) * ((k : ℂ) + 1/2) = (E : ℂ) :=
    mul_right_cancel₀ hk hck
  have hreal : hbarOmega * ((k : ℝ) + 1/2) = E := by
    have := congrArg Complex.re hcancel
    simpa using this
  rw [energy]
  linarith

/-- No eigenstate of the ladder Hamiltonian has energy below `E_0`.

升降哈密顿量不存在能量低于 `E_0` 的本征态。 -/
theorem spectrum_ge_ground (hbarOmega : ℝ) (h0 : 0 ≤ hbarOmega) (ψ : State)
    (hψ : ψ ≠ 0) (E : ℝ)
    (heig : hamiltonian hbarOmega ψ = fun n => (E : ℂ) * ψ n) :
    energy hbarOmega 0 ≤ E := by
  obtain ⟨v, hv⟩ := spectrum_eq_energy hbarOmega ψ hψ E heig
  rw [hv]
  exact ground_energy_le hbarOmega h0 v

/-! ### Ladder action on normalized eigenstates -/

/-- Lowering on `ψ_{v+1}` gives `√(v+1) ψ_v`.

降算符作用在 `ψ_{v+1}` 上给出 `√(v+1) ψ_v`。 -/
theorem lowering_basis_succ (v : ℕ) :
    lowering (basis (v + 1)) = fun n => (sqrtNat (v + 1) : ℂ) * basis v n := by
  funext n
  by_cases h : n = v
  · subst h
    simp [lowering, basis]
  · simp [lowering, basis, h]

/-- Raising on `ψ_v` gives `√(v+1) ψ_{v+1}`.

升算符作用在 `ψ_v` 上给出 `√(v+1) ψ_{v+1}`。 -/
theorem raising_basis (v : ℕ) :
    raising (basis v) = fun n => (sqrtNat (v + 1) : ℂ) * basis (v + 1) n := by
  funext n
  cases n with
  | zero => simp [raising, basis]
  | succ k =>
      simp only [raising, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      by_cases h : k = v
      · subst h
        simp [basis]
      · have hk : k ≠ v := h
        simp [basis, hk]

/-- The ladder terminates: `a_- ψ_0 = 0`.

阶梯终止：`a_- ψ_0 = 0`。 -/
theorem lowering_basis_zero : lowering (basis 0) = 0 := by
  funext n
  simp [lowering, basis]

/-- If `a_- ψ = 0`, then the number operator annihilates `ψ`.

若 `a_- ψ = 0`，则数算符湮灭 `ψ`。 -/
theorem numberOp_zero_of_lowering_eq_zero (ψ : State) (h : lowering ψ = 0) :
    numberOp ψ = 0 := by
  rw [numberOp_eq_raise_lower, h]
  funext n
  simp [raising]

/-- If a nonzero eigenstate is annihilated by `a_-`, its energy is exactly the
zero-point energy; hence no lower state exists.

若非零本征态被 `a_-` 湮灭，则其能量恰为零点能；因此不存在更低能态。 -/
theorem energy_eq_ground_of_lowering_eq_zero (hbarOmega : ℝ) (ψ : State)
    (hψ : ψ ≠ 0) (E : ℝ) (hzero : lowering ψ = 0)
    (heig : hamiltonian hbarOmega ψ = fun n => (E : ℂ) * ψ n) :
    E = energy hbarOmega 0 := by
  have hN : numberOp ψ = 0 := numberOp_zero_of_lowering_eq_zero ψ hzero
  have hex : ∃ k : ℕ, ψ k ≠ 0 := by
    by_contra h
    have hzero' : ∀ k, ψ k = 0 := by
      intro k
      by_contra hk
      exact h ⟨k, hk⟩
    exact hψ (funext hzero')
  obtain ⟨k, hk⟩ := hex
  have hNk : (k : ℂ) * ψ k = 0 := by
    have := congrFun hN k
    simpa [numberOp] using this
  have hk_eq := congrFun heig k
  have hham : (hbarOmega : ℂ) * ((k : ℂ) + 1/2) * ψ k =
      (hbarOmega : ℂ) * (1/2 : ℂ) * ψ k := by
    calc
      (hbarOmega : ℂ) * ((k : ℂ) + 1/2) * ψ k
          = (hbarOmega : ℂ) * ((k : ℂ) * ψ k + (1/2 : ℂ) * ψ k) := by ring
      _ = (hbarOmega : ℂ) * (0 + (1/2 : ℂ) * ψ k) := by rw [hNk]
      _ = (hbarOmega : ℂ) * (1/2 : ℂ) * ψ k := by ring
  have hck : (hbarOmega : ℂ) * (1/2 : ℂ) * ψ k = (E : ℂ) * ψ k := by
    rw [← hham]
    simpa [hamiltonian] using hk_eq
  have hcancel : (hbarOmega : ℂ) * (1/2 : ℂ) = (E : ℂ) :=
    mul_right_cancel₀ hk hck
  have hreal : hbarOmega * (1/2 : ℝ) = E := by
    have := congrArg Complex.re hcancel
    simpa using this
  rw [ground_energy]
  linarith

end
end HOE
