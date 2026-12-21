/-
  ChemLean.CHRATIO — Curtin–Hammett fast-equilibrium product-ratio law
  Theory card TH-000268, version 1.

  【中文】本模块复用 kernel 的 `PreEquilibriumApprox`、`ConcentrationTrajectory` 与
  `QuantityConvention`。`CurtinHammettNetwork` 明确承载双反应物维持预平衡、两条不可逆
  一级产物通道、固定正速率常数与零产物初值；它不声称从任意有限互变速率推出该模型。
  预平衡采用交叉相乘形式 $[B](t)=K_{AB}[A](t)$，在 $[A](t)\ne0$ 时等价于卡片的
  $[B](t)/[A](t)=K_{AB}$。所有假设均可通过结构投影或显式字段实例化定理检查。

  [English] This module reuses the kernel `PreEquilibriumApprox`,
  `ConcentrationTrajectory`, and `QuantityConvention`. `CurtinHammettNetwork`
  explicitly carries maintained pre-equilibrium for two reactants, two irreversible
  first-order product channels, fixed positive rate constants, and zero initial
  product concentrations. It does not claim to derive this model from arbitrary
  finite interconversion rates. Pre-equilibrium is recorded in cross-multiplied
  form $[B](t)=K_{AB}[A](t)$, which is equivalent to the card's
  $[B](t)/[A](t)=K_{AB}$ whenever $[A](t)\ne0$. Every assumption is inspectable
  through a structure projection or the explicit-field instantiation theorem.
-/

import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

noncomputable section

namespace ChemLean.CHRATIO

open ChemLean.Kernel

/-- 【中文】维持预平衡的双反应物—双产物动力学模型。字段 `preEquilibrium` 承载
    $q_{AB},q_{BA}>0$ 与 $K_{AB}=q_{AB}/q_{BA}$；`maintainedPreEquilibrium` 是
    $[B](t)=K_{AB}[A](t)$；两个 `productRate` 字段是卡片一级产物生成速率的
    `HasDerivAt` 形式；两个初值字段编码两种产物在 $t=0$ 时浓度为零。
    [English] A maintained-pre-equilibrium two-reactant/two-product kinetic model.
    The field `preEquilibrium` carries $q_{AB},q_{BA}>0$ and
    $K_{AB}=q_{AB}/q_{BA}$; `maintainedPreEquilibrium` is
    $[B](t)=K_{AB}[A](t)$; the two `productRate` fields are the `HasDerivAt`
    form of the card's first-order product-formation rates; and the two initial
    fields encode zero product concentrations at $t=0$. -/
structure CurtinHammettNetwork where
  preEquilibrium : PreEquilibriumApprox
  kA : ℝ
  kB : ℝ
  kA_pos : 0 < kA
  kB_pos : 0 < kB
  A : ConcentrationTrajectory
  B : ConcentrationTrajectory
  PA : ConcentrationTrajectory
  PB : ConcentrationTrajectory
  maintainedPreEquilibrium : ∀ t : ℝ, 0 ≤ t →
    B.conc t = preEquilibrium.K_eq * A.conc t
  productRateA : ∀ t : ℝ, 0 ≤ t → HasDerivAt PA.conc (kA * A.conc t) t
  productRateB : ∀ t : ℝ, 0 ≤ t → HasDerivAt PB.conc (kB * B.conc t) t
  productA_initial : PA.conc 0 = 0
  productB_initial : PB.conc 0 = 0

/-- 【中文】$A\to P_A$ 的瞬时一级生成速率 $k_A[A](t)$，单位为
    $\mathrm{mol\,L^{-1}\,s^{-1}}$。
    [English] The instantaneous first-order formation rate $k_A[A](t)$ for
    $A\to P_A$, in $\mathrm{mol\,L^{-1}\,s^{-1}}$. -/
def formationRateA (N : CurtinHammettNetwork) (t : ℝ) : ℝ :=
  N.kA * N.A.conc t

/-- 【中文】$B\to P_B$ 的瞬时一级生成速率 $k_B[B](t)$，单位为
    $\mathrm{mol\,L^{-1}\,s^{-1}}$。
    [English] The instantaneous first-order formation rate $k_B[B](t)$ for
    $B\to P_B$, in $\mathrm{mol\,L^{-1}\,s^{-1}}$. -/
def formationRateB (N : CurtinHammettNetwork) (t : ℝ) : ℝ :=
  N.kB * N.B.conc t

/-- 【中文】快速平衡分支比
    $$R_{B/A}=\frac{k_B}{k_A}K_{AB}=\frac{k_B}{k_A}\frac{q_{AB}}{q_{BA}}.$$
    它是无量纲产物比，不是额外的热力学平衡常数。
    [English] The fast-equilibrium branching ratio
    $$R_{B/A}=\frac{k_B}{k_A}K_{AB}=\frac{k_B}{k_A}\frac{q_{AB}}{q_{BA}}.$$
    It is a dimensionless product ratio, not an additional thermodynamic
    equilibrium constant. -/
def branchingRatio (N : CurtinHammettNetwork) : ℝ :=
  (N.kB / N.kA) * N.preEquilibrium.K_eq

/-- 【中文】单位与参考态约定：四种浓度共用 $\mathrm{mol/L}$，四个一级速率常数共用
    $\mathrm{s^{-1}}$，$K_{AB}$ 与所有产物/速率比均为无量纲；参考态为固定均匀混合
    反应条件，不引入热力学标准态。
    [English] Unit and reference convention: all four concentrations use
    $\mathrm{mol/L}$, all four first-order rate constants use $\mathrm{s^{-1}}$,
    and $K_{AB}$ and all product/rate ratios are dimensionless. The reference is
    fixed homogeneous well-mixed reaction conditions; no thermodynamic standard
    state is introduced. -/
def chratioConvention : QuantityConvention where
  symbol := "A, B, P_A, P_B; q_AB, q_BA, k_A, k_B; K_AB; R_{B/A}"
  unit := "concentrations: mol/L; first-order rate constants: s^-1; K_AB and ratios: dimensionless"
  reference := "fixed homogeneous well-mixed conditions / 固定均匀混合条件; no thermodynamic standard state / 无热力学标准态"

/-- 【中文】非平凡性见证的互变数据：$q_{AB}=1$、$q_{BA}=10$，故
    $K_{AB}=1/10$，均为正。
    [English] Interconversion data for the non-vacuity witness:
    $q_{AB}=1$ and $q_{BA}=10$, so $K_{AB}=1/10$; both are positive. -/
def witnessPreEquilibrium : PreEquilibriumApprox where
  kForward := 1
  kReverse := 10
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- 【中文】见证模型：$[A]=1$、$[B]=1/10$、$[P_A]=t$、$[P_B]=10t$，
    $k_A=1$、$k_B=100$。较少布居的 $B$ 产生较多产物。
    [English] Witness model: $[A]=1$, $[B]=1/10$, $[P_A]=t$, $[P_B]=10t$,
    $k_A=1$, and $k_B=100$. The less populated reactant $B$ forms more product. -/
def witnessNetwork : CurtinHammettNetwork where
  preEquilibrium := witnessPreEquilibrium
  kA := 1
  kB := 100
  kA_pos := by norm_num
  kB_pos := by norm_num
  A := { conc := fun _ => 1 }
  B := { conc := fun _ => 1 / 10 }
  PA := { conc := fun t => t }
  PB := { conc := fun t => t * 10 }
  maintainedPreEquilibrium := by
    intro t _ht
    norm_num [witnessPreEquilibrium, PreEquilibriumApprox.K_eq]
  productRateA := by
    intro t _ht
    simpa using (hasDerivAt_id' t)
  productRateB := by
    intro t _ht
    convert (hasDerivAt_id' t).mul_const 10 using 1; norm_num
  productA_initial := by norm_num
  productB_initial := by norm_num

end ChemLean.CHRATIO
