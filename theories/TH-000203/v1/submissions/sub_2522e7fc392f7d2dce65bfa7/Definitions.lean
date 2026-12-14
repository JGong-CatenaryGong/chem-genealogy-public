/-
  TH-000203 — Second-Order Integrated Rate Law and Half-Life (SECONDORDER)

  Definitions module.

  A `SecondOrderLoss` is the card's single-variable deterministic second-order
  loss model.  It reuses the kernel's `ConcentrationTrajectory`; positivity,
  the differential equation, and the initial condition are exported structure
  fields rather than hidden typeclass assumptions.

  理论卡编号 TH-000203 —— 二阶积分速率方程与半衰期（SECONDORDER），定义模块。

  `SecondOrderLoss` 是理论卡的单变量确定性二阶消失模型。它复用 kernel 的
  `ConcentrationTrajectory`；正性、微分方程和初值条件均为导出的结构字段，
  而不是隐藏的 typeclass 假设。
-/

import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open ChemLean.Kernel

namespace SECONDORDER

/-- Single-reactant deterministic second-order loss on the nonnegative time
    domain.  `C0` is positive as a consequence of `initial` and `conc_pos`; no
    independent hidden premise is added. -/
structure SecondOrderLoss extends ConcentrationTrajectory where
  k : ℝ
  C0 : ℝ
  k_pos : 0 < k
  conc_pos : ∀ t : ℝ, 0 ≤ t → 0 < conc t
  ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt conc (-k * conc t ^ 2) t
  initial : conc 0 = C0

/-- Reciprocal concentration $1/C(t)$. -/
def SecondOrderLoss.reciprocal (M : SecondOrderLoss) (t : ℝ) : ℝ :=
  1 / M.conc t

/-- Closed-form second-order concentration trajectory. -/
def SecondOrderLoss.solution (M : SecondOrderLoss) (t : ℝ) : ℝ :=
  M.C0 / (1 + M.k * M.C0 * t)

/-- Initial half-life $1/(kC_0)$. -/
def SecondOrderLoss.halfLife (M : SecondOrderLoss) : ℝ :=
  1 / (M.k * M.C0)

/-- Additional interval from time `t0` that halves the concentration there. -/
def SecondOrderLoss.halfLifeFrom (M : SecondOrderLoss) (t0 : ℝ) : ℝ :=
  1 / (M.k * M.conc t0)

/-- Explicit positive second-order trajectory used for nonvacuity checks. -/
def explicitConcentration (k C0 t : ℝ) : ℝ :=
  C0 / (1 + k * C0 * t)

/-- A concrete model satisfying every field of `SecondOrderLoss`, constructed
    from the closed-form trajectory.  This is a witness, not a fixed instance
    used by the main theorems. -/
def explicitLoss (k C0 : ℝ) (hk : 0 < k) (hC0 : 0 < C0) : SecondOrderLoss where
  conc := explicitConcentration k C0
  convention := {
    symbol := "C(t)"
    unit := "mol/m^3"
    reference := "single-reactant deterministic second-order loss"
  }
  k := k
  C0 := C0
  k_pos := hk
  conc_pos := by
    intro t ht
    dsimp [explicitConcentration]
    exact div_pos hC0 (by positivity)
  ode := by
    intro t ht
    have hden : 1 + k * C0 * t ≠ 0 := ne_of_gt (by positivity)
    have hnum : HasDerivAt (fun _ : ℝ => C0) 0 t := hasDerivAt_const t C0
    have hden' : HasDerivAt (fun x : ℝ => 1 + k * C0 * x) (k * C0) t := by
      convert HasDerivAt.add (hasDerivAt_const t (1 : ℝ))
        (hasDerivAt_const_mul (k * C0)) using 1
      simp
    have hd := hnum.fun_div hden' hden
    convert hd using 1
    · rfl
    · dsimp [explicitConcentration]
      field_simp [hden]
      ring
  initial := by
    simp [explicitConcentration]

end SECONDORDER
