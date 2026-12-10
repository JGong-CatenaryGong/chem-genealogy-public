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
import ChemLean.Kernel.Spectral
import ChemLean.Kernel.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Tactic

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
