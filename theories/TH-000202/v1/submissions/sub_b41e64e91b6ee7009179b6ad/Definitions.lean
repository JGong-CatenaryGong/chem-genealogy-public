/-
  ChemLean.REVFIRST — Reversible First-Order Reaction Relaxation
  Definitions module.

  【中文】本模块复用 kernel 的 `ChemLean.Kernel.ConcentrationTrajectory` 与
  `ChemLean.Kernel.RateLaw`，并定义理论卡点名的封闭双状态可逆一阶模型：
  $A\\xrightleftharpoons[k_r]{k_f}B$。模型字段显式记录 $k_f>0$、$k_r>0$、
  $C_{tot}\\ge0$、$C_A(0)\\ge0$ 以及由 $C_B(0)=C_{tot}-C_A(0)\\ge0$ 得到的
  $C_A(0)\\le C_{tot}$。浓度以 $\\mathrm{mol\\,m^{-3}}$ 计，速率常数以
  $\\mathrm{s^{-1}}$ 计；Lean 中取相干 SI 单位制下的实数。

  [English] This module reuses the kernel's `ChemLean.Kernel.ConcentrationTrajectory`
  and `ChemLean.Kernel.RateLaw` and defines the closed two-state reversible first-order
  model $A\\xrightleftharpoons[k_r]{k_f}B$ named by the theory card. Its fields explicitly
  record $k_f>0$, $k_r>0$, $C_{tot}\\ge0$, $C_A(0)\\ge0$, and
  $C_A(0)\\le C_{tot}$, the last following from $C_B(0)=C_{tot}-C_A(0)\\ge0$.
  Concentrations are in $\\mathrm{mol\\,m^{-3}}$ and rate constants in
  $\\mathrm{s^{-1}}$; Lean represents them by real numbers in coherent SI units.
-/
import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ChemLean.REVFIRST

open scoped Topology

noncomputable section

/-- 【中文】封闭双状态可逆一阶模型的显式参数与约束。
所有约束均为结构字段，可通过标准投影访问；不隐藏额外物理假设。
[English] Explicit parameters and constraints of the closed two-state reversible
first-order model. Every constraint is a structure field accessible through the
standard projections; no additional physical hypothesis is hidden. -/
structure ReversibleFirstOrderModel where
  kf : ℝ
  kr : ℝ
  ctot : ℝ
  a0 : ℝ
  kf_pos : 0 < kf
  kr_pos : 0 < kr
  ctot_nonneg : 0 ≤ ctot
  a0_nonneg : 0 ≤ a0
  a0_le_ctot : a0 ≤ ctot

/-- 【中文】总弛豫速率 $\\lambda=k_f+k_r$。
[English] Total relaxation rate $\\lambda=k_f+k_r$. -/
def relaxationRate (kf kr : ℝ) : ℝ := kf + kr

/-- 【中文】$A$ 的平衡浓度 $C_A^{eq}=k_rC_{tot}/\\lambda$。
[English] Equilibrium concentration of $A$,
$C_A^{eq}=k_rC_{tot}/\\lambda$. -/
def equilibriumA (kf kr ctot : ℝ) : ℝ :=
  kr * ctot / relaxationRate kf kr

/-- 【中文】$B$ 的平衡浓度 $C_B^{eq}=k_fC_{tot}/\\lambda$。
[English] Equilibrium concentration of $B$,
$C_B^{eq}=k_fC_{tot}/\\lambda$. -/
def equilibriumB (kf kr ctot : ℝ) : ℝ :=
  kf * ctot / relaxationRate kf kr

/-- 【中文】弛豫时间 $\\tau=(k_f+k_r)^{-1}$；定义不含 $C_{tot}$，因此与总浓度无关。
[English] Relaxation time $\\tau=(k_f+k_r)^{-1}$; its definition contains no
$C_{tot}$ and is therefore independent of total concentration. -/
def relaxationTime (kf kr : ℝ) : ℝ := (relaxationRate kf kr)⁻¹

/-- 【中文】显式解
$C_A(t)=C_A^{eq}+[C_A(0)-C_A^{eq}]e^{-\\lambda t}$。
[English] Explicit solution
$C_A(t)=C_A^{eq}+[C_A(0)-C_A^{eq}]e^{-\\lambda t}$. -/
def explicitA (kf kr ctot a0 t : ℝ) : ℝ :=
  equilibriumA kf kr ctot +
    (a0 - equilibriumA kf kr ctot) * Real.exp (-(relaxationRate kf kr) * t)

/-- 【中文】由 $A+B$ 守恒得到的
$C_B(t)=C_{tot}-C_A(t)$。
[English] The concentration $C_B(t)=C_{tot}-C_A(t)$ obtained from conservation
of $A+B$. -/
def explicitB (kf kr ctot a0 t : ℝ) : ℝ :=
  ctot - explicitA kf kr ctot a0 t

/-- 【中文】把浓度函数包装为 kernel 的浓度轨迹，并显式采用
$\\mathrm{mol\\,m^{-3}}$ 的封闭反应器约定。
[English] Wrap a concentration function in the kernel concentration-trajectory
interface with the explicit closed-reactor convention in
$\\mathrm{mol\\,m^{-3}}$. -/
def concentrationTrajectory (symbol : String) (c : ℝ → ℝ) :
    ChemLean.Kernel.ConcentrationTrajectory where
  conc := c
  convention := {
    symbol := symbol
    unit := "mol/m^3"
    reference := "closed homogeneous two-state reactor"
  }

/-- 【中文】模型 $M$ 的 $A$ 浓度轨迹。
[English] The $A$ concentration trajectory of model $M$. -/
def aTrajectory (M : ReversibleFirstOrderModel) :
    ChemLean.Kernel.ConcentrationTrajectory :=
  concentrationTrajectory "C_A(t)" (explicitA M.kf M.kr M.ctot M.a0)

/-- 【中文】模型 $M$ 的 $B$ 浓度轨迹。
[English] The $B$ concentration trajectory of model $M$. -/
def bTrajectory (M : ReversibleFirstOrderModel) :
    ChemLean.Kernel.ConcentrationTrajectory :=
  concentrationTrajectory "C_B(t)" (explicitB M.kf M.kr M.ctot M.a0)

/-- 【中文】$A$ 的经典解条件：初始值为 $C_A(0)$，且在所有实数时间满足
$\\dot C_A=-k_fC_A+k_r(C_{tot}-C_A)$。物理衰减结论另在 $t\\ge0$ 上陈述。
[English] Classical-solution condition for $A$: the initial value is $C_A(0)$ and
$\\dot C_A=-k_fC_A+k_r(C_{tot}-C_A)$ holds at every real time. Physical decay
conclusions are stated separately for $t\\ge0$. -/
def IsReversibleFirstOrderSolution (kf kr ctot a0 : ℝ)
    (CA : ChemLean.Kernel.ConcentrationTrajectory) : Prop :=
  CA.conc 0 = a0 ∧
    ∀ t, HasDerivAt CA.conc (-kf * CA.conc t + kr * (ctot - CA.conc t)) t

/-- 【中文】$A$ 的净生成速率 $r_A=-k_fC_A+k_rC_B$。
[English] Net production rate of $A$,
$r_A=-k_fC_A+k_rC_B$. -/
def netRate (kf kr cA cB : ℝ) : ℝ := -kf * cA + kr * cB

/-- 【中文】把模型显式轨迹的净速率包装为 kernel 的 `RateLaw`。
[English] Wrap the net rate of the model's explicit trajectory in the kernel
`RateLaw` interface. -/
def netRateLaw (M : ReversibleFirstOrderModel) : ChemLean.Kernel.RateLaw where
  rate := fun t => netRate M.kf M.kr ((aTrajectory M).conc t) ((bTrajectory M).conc t)
  convention := {
    symbol := "r_A(t)"
    unit := "mol/(m^3*s)"
    reference := "net rate of A in a closed reversible first-order reaction"
  }

/-- 【中文】把结构中显式约束解包为初始 $A,B$ 浓度均非负。
[English] Unpack the explicit structure fields to show that both initial
concentrations of $A$ and $B$ are nonnegative. -/
theorem initialConcentrations_nonneg (M : ReversibleFirstOrderModel) :
    0 ≤ M.a0 ∧ 0 ≤ M.ctot - M.a0 :=
  ⟨M.a0_nonneg, sub_nonneg.mpr M.a0_le_ctot⟩

end

end ChemLean.REVFIRST
