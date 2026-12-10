/-
  Theory TH-000158 — Quantum Harmonic Oscillator and Ladder Operators
  Root module.

  The artifact formalizes the theory card's ladder-algebra construction of the
  one-dimensional harmonic-oscillator spectrum and eigenfunctions.

  Main results:

  1. `commutator_lowering_raising`: `[a_-, a_+] = 1` on coefficient states.
  2. `numberOp_eq_raise_lower` and `hamiltonian_eq_ladder`:
     `a_+ a_- = N` and `H = ħω(a_+ a_- + 1/2)`.
  3. `hamiltonian_basis`: `H ψ_v = E_v ψ_v` with
     `E_v = (v + 1/2) ħω`; `energy_spacing` gives spacing `ħω`;
     `ground_energy` gives `E_0 = ħω/2`; `ground_energy_pos` gives nonzero
     zero-point energy for `ħω > 0`.
  4. `spectrum_eq_energy`: every nonzero eigenstate in this representation
     has one of the energies `E_v`; `spectrum_ge_ground` excludes energies
     below `E_0`.
  5. `lowering_basis_succ`, `raising_basis`, `lowering_basis_zero`:
     `a_- ψ_{v+1} = √(v+1) ψ_v`, `a_+ ψ_v = √(v+1) ψ_{v+1}`,
     `a_- ψ_0 = 0`.
  6. `energy_eq_ground_of_lowering_eq_zero`: an eigenstate annihilated by
     `a_-` has exactly the zero-point energy, so the ladder terminates and no
     lower-energy state exists.
  7. `canonical_commutator`: the ladder-built position and momentum satisfy
     `[x,p] = iħ`; `aMinusFromXP_eq_lowering` and `aPlusFromXP_eq_raising`
     identify the card's combinations `(2ħmω)^(-1/2)(mω x ∓ i p)` with the
     shifts.
  8. `gaussianHermite_zero` and `gaussianHermite_zero_pos`: the
     Gaussian–Hermite family has the card's form, and its `v=0` member is the
     positive Gaussian `N_0 exp(-αx²/2)`.

  The formal model is the exact number-basis representation.  It does not
  solve the differential equation; instead it realizes the card's algebraic
  ladder mechanism.  The explicit normalization constants `N_v` and the
  derivation of the Gaussian–Hermite functions as solutions of the
  time-independent Schrödinger equation are recorded as premise gaps in
  `report.json`.

  理论卡 TH-000158 —— 量子谐振子与升降算符，根模块。

  本工件形式化理论卡关于一维谐振子能谱与本征函数的升降代数构造。

  主要结果：

  1. `commutator_lowering_raising`：系数状态上 `[a_-, a_+] = 1`。
  2. `numberOp_eq_raise_lower` 与 `hamiltonian_eq_ladder`：
     `a_+ a_- = N` 且 `H = ħω(a_+ a_- + 1/2)`。
  3. `hamiltonian_basis`：`H ψ_v = E_v ψ_v`，其中
     `E_v = (v + 1/2) ħω`；`energy_spacing` 给出间距 `ħω`；
     `ground_energy` 给出 `E_0 = ħω/2`；`ground_energy_pos` 给出
     `ħω > 0` 时非零零点能。
  4. `spectrum_eq_energy`：该表示中每个非零本征态的能量都是某个 `E_v`；
     `spectrum_ge_ground` 排除低于 `E_0` 的能量。
  5. `lowering_basis_succ`、`raising_basis`、`lowering_basis_zero`：
     `a_- ψ_{v+1} = √(v+1) ψ_v`、`a_+ ψ_v = √(v+1) ψ_{v+1}`、
     `a_- ψ_0 = 0`。
  6. `energy_eq_ground_of_lowering_eq_zero`：被 `a_-` 湮灭的本征态能量
     恰为零点能，故阶梯终止且不存在更低能态。
  7. `canonical_commutator`：由升降算符构造的位置与动量满足
     `[x,p] = iħ`；`aMinusFromXP_eq_lowering` 与
     `aPlusFromXP_eq_raising` 将理论卡的
     `(2ħmω)^(-1/2)(mω x ∓ i p)` 认同为移位算符。
  8. `gaussianHermite_zero` 与 `gaussianHermite_zero_pos`：
     Gaussian–Hermite 族具有理论卡形式，其 `v=0` 成员为正的高斯
     `N_0 exp(-αx²/2)`。

  形式模型采用精确的数基表示。它不求解微分方程，而是实现理论卡的代数
  升降机制。显式归一化常数 `N_v` 以及 Gaussian–Hermite 函数作为定态
  Schrödinger 方程解的推导，记录在 `report.json` 的 `premise_gaps` 中。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
