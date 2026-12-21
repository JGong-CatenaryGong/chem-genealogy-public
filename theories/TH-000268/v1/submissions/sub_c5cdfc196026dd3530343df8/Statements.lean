/-
  ChemLean.CHRATIO — Public statement layer.

  【中文】公开结果包括：(1) 瞬时产物生成速率比等于两个一级速率之比，并等于
  $(k_B/k_A)K_{AB}$；(2) 零初值下累积产物满足
  $[P_B](t)=((k_B/k_A)K_{AB})[P_A](t)$；(3) 主定理以完全显式字段陈述：当
  $t\ge0$ 且 $[P_A](t)>0$ 时，$[P_B](t)/[P_A](t)=(k_B/k_A)K_{AB}$。
  具体见证说明较少布居构象可以主导产物分布。

  [English] The public results are: (1) the instantaneous product-formation rate
  ratio equals both the ratio of the two first-order rates and
  $(k_B/k_A)K_{AB}$; (2) with zero initial values, the accumulated products obey
  $[P_B](t)=((k_B/k_A)K_{AB})[P_A](t)$; and (3) the primary theorem, stated with
  fully explicit fields, gives $[P_B](t)/[P_A](t)=(k_B/k_A)K_{AB}$ when
  $t\ge0$ and $[P_A](t)>0$. A concrete witness exhibits product dominance by the
  less populated conformer.
-/

import Proofs

namespace ChemLean.CHRATIO

open ChemLean.Kernel

/-- 【中文】瞬时 Curtin–Hammett 速率比。若 $[A](t)\ne0$，则
    $$\frac{d[P_B]/dt}{d[P_A]/dt}
      =\frac{k_B[B](t)}{k_A[A](t)}
      =\frac{k_B}{k_A}K_{AB}.$$
    [English] The instantaneous Curtin–Hammett rate ratio. If $[A](t)\ne0$, then
    $$\frac{d[P_B]/dt}{d[P_A]/dt}
      =\frac{k_B[B](t)}{k_A[A](t)}
      =\frac{k_B}{k_A}K_{AB}.$$ -/
theorem curtin_hammett_rate_ratio (N : CurtinHammettNetwork) {t : ℝ}
    (ht : 0 ≤ t) (hA : N.A.conc t ≠ 0) :
    deriv N.PB.conc t / deriv N.PA.conc t =
        formationRateB N t / formationRateA N t ∧
      deriv N.PB.conc t / deriv N.PA.conc t = branchingRatio N :=
  product_formation_rate_ratio N ht hA

/-- 【中文】零初值下的累积产物分支恒等式：
    $[P_B](t)=((k_B/k_A)K_{AB})[P_A](t)$。该结论由瞬时速率成比例与零导数恒为常数
    定理得到，不是定义展开。
    [English] The accumulated-product branching identity with zero initial values:
    $[P_B](t)=((k_B/k_A)K_{AB})[P_A](t)$. It follows from proportional instantaneous
    rates and the interval zero-derivative mean-value theorem, not from definitional
    unfolding. -/
theorem curtin_hammett_product_balance (N : CurtinHammettNetwork) {t : ℝ}
    (ht : 0 ≤ t) :
    N.PB.conc t = branchingRatio N * N.PA.conc t :=
  product_balance N ht

/-- 【中文】**主定理：Curtin–Hammett 快速平衡累积产物比定律。**
    给定 $q_{AB},q_{BA}>0$（由 `PreEquilibriumApprox` 承载）、$k_A,k_B>0$、维持预均衡
    $[B](t)=K_{AB}[A](t)$、两条不可逆一级产物通道的导数律，以及两种产物在 $t=0$
    时浓度为零；则对任意 $t\ge0$，只要 $[P_A](t)>0$，就有
    $$\frac{[P_B](t)}{[P_A](t)}
      =\frac{k_B}{k_A}K_{AB}
      =\frac{k_B}{k_A}\frac{q_{AB}}{q_{BA}}.$$
    本定理是维持预均衡极限区域中的条件性动力学定理，不是任意有限互变速率下的精确
    恒等式，也不描述产物自身达到热力学平衡的情形。
    [English] **Primary theorem: the Curtin–Hammett fast-equilibrium accumulated
    product-ratio law.** Given $q_{AB},q_{BA}>0$ (carried by
    `PreEquilibriumApprox`), $k_A,k_B>0$, maintained pre-equilibrium
    $[B](t)=K_{AB}[A](t)$, the derivative laws of the two irreversible first-order
    product channels, and zero product concentrations at $t=0$, for every
    $t\ge0$ with $[P_A](t)>0$,
    $$\frac{[P_B](t)}{[P_A](t)}
      =\frac{k_B}{k_A}K_{AB}
      =\frac{k_B}{k_A}\frac{q_{AB}}{q_{BA}}.$$
    This is a conditional kinetic theorem in the maintained-pre-equilibrium limiting
    regime, not an exact identity at arbitrary finite interconversion rates and not
    a description of products at their own thermodynamic equilibrium. -/
theorem curtin_hammett_product_ratio
    (P : PreEquilibriumApprox) (kA kB : ℝ) (hkA : 0 < kA) (hkB : 0 < kB)
    (A B PA PB : ConcentrationTrajectory)
    (hpre : ∀ t : ℝ, 0 ≤ t → B.conc t = P.K_eq * A.conc t)
    (hPA : ∀ t : ℝ, 0 ≤ t → HasDerivAt PA.conc (kA * A.conc t) t)
    (hPB : ∀ t : ℝ, 0 ≤ t → HasDerivAt PB.conc (kB * B.conc t) t)
    (hPA0 : PA.conc 0 = 0) (hPB0 : PB.conc 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < PA.conc t) :
    PB.conc t / PA.conc t = (kB / kA) * P.K_eq :=
  curtin_hammett_product_ratio_core P kA kB hkA hkB A B PA PB hpre hPA hPB
    hPA0 hPB0 ht hpos

/-- 【中文】主定理在具体见证模型上的非空实例，产物比为 $10$。
    [English] A non-vacuous instance of the primary theorem in the concrete witness
    model, with product ratio $10$. -/
theorem witness_product_ratio :
    witnessNetwork.PB.conc 1 / witnessNetwork.PA.conc 1 = 10 :=
  witness_product_ratio_eq_ten_core

/-- 【中文】具体见证中较少布居的 $B$ 主导产物：在 $t=1$ 时 $[B]<[A]$ 但
    $[P_B]>[P_A]$。
    [English] In the concrete witness, the less populated $B$ dominates the product:
    at $t=1$, $[B]<[A]$ but $[P_B]>[P_A]$. -/
theorem witness_minor_conformer_dominates :
    witnessNetwork.B.conc 1 < witnessNetwork.A.conc 1 ∧
      witnessNetwork.PA.conc 1 < witnessNetwork.PB.conc 1 :=
  witness_minor_conformer_dominates_core

end ChemLean.CHRATIO
