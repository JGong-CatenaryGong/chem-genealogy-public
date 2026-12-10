/-
  Theory TH-000158 — Quantum Harmonic Oscillator and Ladder Operators
  Wavefunction and canonical-position/momentum module.

  理论卡 TH-000158 —— 量子谐振子与升降算符，本征函数与正则位置/动量模块。

  This file supplies the parts of the card that go beyond the abstract ladder
  spectrum:

  * `xScale`, `pScale`: the standard normalizations making
    `x = √(ħ/(2mω))(a_- + a_+)` and `p = i√(ħmω/2)(a_+ - a_-)`.
  * `pScale_eq_mul_xScale`, `two_pScale_eq_sqrt`, and
    `xScale_mul_pScale`: the elementary square-root identities used to match
    the card's `a_±` formula.
  * `commutator_xp` and `canonical_commutator`: `[x,p] = iħ` for the
    position/momentum operators built from the ladder.
  * `aMinusFromXP_eq_lowering`, `aPlusFromXP_eq_raising`: the card's
    combinations `(2ħmω)^(-1/2)(mω x ± i p)` coincide with the shifts
    `lowering` and `raising`.
  * `gaussianHermite_zero`: the `v=0` Gaussian–Hermite function is exactly
    `N_0 exp(-αx²/2)`, and `gaussianHermite_zero_pos` records its positivity.
-/
import Proofs.Core

namespace HOE
open ChemLean.Kernel

noncomputable section

/-! ### Square-root scales -/

/-- The position and momentum scales multiply to `ħ/2`.

位置标度与动量标度之积为 `ħ/2`。 -/
theorem xScale_mul_pScale (m omega hbar : ℝ) (hm : 0 < m) (homega : 0 < omega)
    (hh : 0 < hbar) : xScale m omega hbar * pScale m omega hbar = hbar / 2 := by
  unfold xScale pScale
  rw [← Real.sqrt_mul (by positivity)]
  have hprod : hbar / (2 * m * omega) * (hbar * m * omega / 2) = (hbar / 2) ^ 2 := by
    field_simp
  rw [hprod, Real.sqrt_sq (by positivity)]

/-- `pScale = mω · xScale`, matching the standard canonical pair.

`pScale = mω · xScale`，与标准正则对一致。 -/
theorem pScale_eq_mul_xScale (m omega hbar : ℝ) (hm : 0 < m) (homega : 0 < omega)
    (hh : 0 < hbar) : pScale m omega hbar = m * omega * xScale m omega hbar := by
  unfold pScale xScale
  have hmw : 0 ≤ m * omega := le_of_lt (mul_pos hm homega)
  calc
    Real.sqrt (hbar * m * omega / 2) =
        Real.sqrt ((m * omega) ^ 2 * (hbar / (2 * m * omega))) := by
      congr 1
      field_simp
    _ = Real.sqrt ((m * omega) ^ 2) * Real.sqrt (hbar / (2 * m * omega)) :=
      Real.sqrt_mul (sq_nonneg (m * omega)) _
    _ = m * omega * Real.sqrt (hbar / (2 * m * omega)) := by rw [Real.sqrt_sq hmw]

/-- `2 pScale = √(2ħmω)`, the denominator of the card's `a_±`.

`2 pScale = √(2ħmω)`，即理论卡 `a_±` 的分母。 -/
theorem two_pScale_eq_sqrt (m omega hbar : ℝ) (hm : 0 < m) (homega : 0 < omega)
    (hh : 0 < hbar) : 2 * pScale m omega hbar = Real.sqrt (2 * hbar * m * omega) := by
  unfold pScale
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

/-! ### Canonical commutator and recovery of the card's `a_±` -/

/-- If `[a_-,a_+] = 1`, then `a_- a_+ = a_+ a_- + 1`.

若 `[a_-,a_+] = 1`，则 `a_- a_+ = a_+ a_- + 1`。 -/
theorem lower_raise_eq (ψ : State) :
    lowering (raising ψ) = raising (lowering ψ) + ψ := by
  have h := commutator_lowering_raising ψ
  rw [sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

/-- Evaluation of `a_-` on the momentum operator.

降算符作用于动量算符后的系数表达式。 -/
theorem lowering_pOp (d : ℝ) (ψ : State) :
    lowering (pOp d ψ) =
      fun n => (d : ℂ) * Complex.I *
        (lowering (raising ψ) n - lowering (lowering ψ) n) := by
  funext n
  simp only [lowering, pOp]
  ring

/-- Evaluation of `a_+` on the momentum operator.

升算符作用于动量算符后的系数表达式。 -/
theorem raising_pOp (d : ℝ) (ψ : State) :
    raising (pOp d ψ) =
      fun n => (d : ℂ) * Complex.I *
        (raising (raising ψ) n - raising (lowering ψ) n) := by
  funext n
  cases n with
  | zero => simp [raising, pOp]
  | succ k =>
      simp only [raising, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, pOp]
      ring

/-- Evaluation of `a_-` on the position operator.

降算符作用于位置算符后的系数表达式。 -/
theorem lowering_xOp (c : ℝ) (ψ : State) :
    lowering (xOp c ψ) =
      fun n => (c : ℂ) * (lowering (lowering ψ) n + lowering (raising ψ) n) := by
  funext n
  simp only [lowering, xOp]
  ring

/-- Evaluation of `a_+` on the position operator.

升算符作用于位置算符后的系数表达式。 -/
theorem raising_xOp (c : ℝ) (ψ : State) :
    raising (xOp c ψ) =
      fun n => (c : ℂ) * (raising (lowering ψ) n + raising (raising ψ) n) := by
  funext n
  cases n with
  | zero => simp [raising, xOp]
  | succ k =>
      simp only [raising, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, xOp]
      ring

/-- The canonical commutator `[x,p] = iħ` for the ladder-built position and
momentum operators, under the scale condition `c·d = ħ/2`.

在标度条件 `c·d = ħ/2` 下，由升降算符构造的位置与动量算符满足
正则对易关系 `[x,p] = iħ`。 -/
theorem commutator_xp (c d hbar : ℝ) (hcd : c * d = hbar / 2) (ψ : State) :
    xOp c (pOp d ψ) - pOp d (xOp c ψ) =
      fun n => (hbar : ℂ) * Complex.I * ψ n := by
  funext n
  have hLR : lowering (raising ψ) = raising (lowering ψ) + ψ := lower_raise_eq ψ
  have hcdC : (c : ℂ) * (d : ℂ) = (hbar : ℂ) / 2 := by
    norm_cast
  simp only [xOp, pOp, Pi.sub_apply]
  rw [lowering_pOp, raising_pOp, lowering_xOp, raising_xOp]
  simp only [Pi.sub_apply]
  rw [hLR]
  simp only [Pi.add_apply]
  ring_nf
  rw [hcdC]
  ring

/-- The card's annihilation combination equals `lowering`.

理论卡中的湮灭组合等于 `lowering`。 -/
theorem aMinusFromXP_eq_lowering (m omega hbar : ℝ) (hm : 0 < m) (homega : 0 < omega)
    (hh : 0 < hbar) (ψ : State) :
    aMinusFromXP m omega hbar ψ = lowering ψ := by
  have hS : Real.sqrt (2 * hbar * m * omega) = 2 * pScale m omega hbar :=
    (two_pScale_eq_sqrt m omega hbar hm homega hh).symm
  have hd : pScale m omega hbar = m * omega * xScale m omega hbar :=
    pScale_eq_mul_xScale m omega hbar hm homega hh
  funext n
  simp only [aMinusFromXP, xOp, pOp]
  rw [hS, hd]
  have hScast2 : ((m * omega * xScale m omega hbar * 2 : ℝ) : ℂ) ≠ 0 := by
    have hx : 0 < xScale m omega hbar := by
      unfold xScale
      positivity
    have hpos : 0 < m * omega * xScale m omega hbar * 2 := by positivity
    exact_mod_cast hpos.ne'
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  field_simp [hScast2]
  push_cast
  ring

/-- The card's creation combination equals `raising`.

理论卡中的产生组合等于 `raising`。 -/
theorem aPlusFromXP_eq_raising (m omega hbar : ℝ) (hm : 0 < m) (homega : 0 < omega)
    (hh : 0 < hbar) (ψ : State) :
    aPlusFromXP m omega hbar ψ = raising ψ := by
  have hS : Real.sqrt (2 * hbar * m * omega) = 2 * pScale m omega hbar :=
    (two_pScale_eq_sqrt m omega hbar hm homega hh).symm
  have hd : pScale m omega hbar = m * omega * xScale m omega hbar :=
    pScale_eq_mul_xScale m omega hbar hm homega hh
  funext n
  simp only [aPlusFromXP, xOp, pOp]
  rw [hS, hd]
  have hScast2 : ((m * omega * xScale m omega hbar * 2 : ℝ) : ℂ) ≠ 0 := by
    have hx : 0 < xScale m omega hbar := by
      unfold xScale
      positivity
    have hpos : 0 < m * omega * xScale m omega hbar * 2 := by positivity
    exact_mod_cast hpos.ne'
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  field_simp [hScast2]
  push_cast
  ring

/-! ### Model-level constants and canonical commutator -/

/-- `ħ = h/(2π)` is positive for the kernel `PhysicalConstants`.

对 kernel `PhysicalConstants`，`ħ = h/(2π)` 为正。 -/
theorem hbar_pos (M : OscillatorModel) : 0 < hbar M := by
  unfold hbar
  exact div_pos M.constants.h_pos (by positivity)

/-- The Gaussian width `α = mω/ħ` is positive.

高斯宽度 `α = mω/ħ` 为正。 -/
theorem alpha_pos (M : OscillatorModel) : 0 < alpha M := by
  unfold alpha
  exact div_pos (mul_pos M.m_pos M.omega_pos) (hbar_pos M)

/-- The zero-point energy of a physical oscillator is strictly positive.

物理谐振子的零点能严格为正。 -/
theorem model_ground_energy_pos (M : OscillatorModel) :
    0 < energy (hbar M * M.omega) 0 := by
  apply ground_energy_pos
  exact mul_pos (hbar_pos M) M.omega_pos

/-- The physical oscillator's ladder-built `x` and `p` satisfy `[x,p] = iħ`.

物理谐振子由升降算符构造的 `x` 与 `p` 满足 `[x,p] = iħ`。 -/
theorem canonical_commutator (M : OscillatorModel) (ψ : State) :
    xOp (xScale M.m M.omega (hbar M))
        (pOp (pScale M.m M.omega (hbar M)) ψ) -
      pOp (pScale M.m M.omega (hbar M))
        (xOp (xScale M.m M.omega (hbar M)) ψ) =
      fun n => (hbar M : ℂ) * Complex.I * ψ n := by
  apply commutator_xp
  exact xScale_mul_pScale M.m M.omega (hbar M) M.m_pos M.omega_pos (hbar_pos M)

/-- Model-level identification of the card's `a_-` with `lowering`.

理论卡 `a_-` 与 `lowering` 的模型级认同。 -/
theorem model_aMinus_eq_lowering (M : OscillatorModel) (ψ : State) :
    aMinusFromXP M.m M.omega (hbar M) ψ = lowering ψ :=
  aMinusFromXP_eq_lowering M.m M.omega (hbar M) M.m_pos M.omega_pos
    (hbar_pos M) ψ

/-- Model-level identification of the card's `a_+` with `raising`.

理论卡 `a_+` 与 `raising` 的模型级认同。 -/
theorem model_aPlus_eq_raising (M : OscillatorModel) (ψ : State) :
    aPlusFromXP M.m M.omega (hbar M) ψ = raising ψ :=
  aPlusFromXP_eq_raising M.m M.omega (hbar M) M.m_pos M.omega_pos
    (hbar_pos M) ψ

/-! ### Gaussian–Hermite wavefunctions -/

/-- At `v = 0`, the Gaussian–Hermite function reduces to the Gaussian
`N_0 exp(-αx²/2)`.

当 `v = 0` 时，Gaussian–Hermite 函数化为高斯形式
`N_0 exp(-αx²/2)`。 -/
theorem gaussianHermite_zero (alp : ℝ) (N : ℕ → ℝ) (x : ℝ) :
    gaussianHermite alp N 0 x = N 0 * Real.exp (-alp * x ^ 2 / 2) := by
  simp [gaussianHermite, physicistsHermite, Polynomial.hermite]

/-- The `v = 0` Gaussian–Hermite function is positive when its normalization
constant is positive.

当归一化常数 `N_0 > 0` 时，`v = 0` 的 Gaussian–Hermite 函数为正。 -/
theorem gaussianHermite_zero_pos (alp : ℝ) (N : ℕ → ℝ) (hN : 0 < N 0) (x : ℝ) :
    0 < gaussianHermite alp N 0 x := by
  rw [gaussianHermite_zero]
  exact mul_pos hN (Real.exp_pos _)

end
end HOE
