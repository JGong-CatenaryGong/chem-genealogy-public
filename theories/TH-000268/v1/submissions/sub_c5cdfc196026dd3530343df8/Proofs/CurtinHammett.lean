/-
  ChemLean.CHRATIO — Core proofs for the maintained-pre-equilibrium branching law.

  【中文】核心证明先把两个一级生成速率之比化为无量纲分支比，再对
  $[P_B]-R_{B/A}[P_A]$ 使用零导数恒为常数定理，并由零初值得到累积产物比。
  这里证明的是维持预均衡假设下的极限动力学关系；不证明有限互变速率下的精确恒等式。

  [English] Core proofs first reduce the ratio of the two first-order formation
  rates to the dimensionless branching ratio, then apply the interval
  zero-derivative mean-value theorem to $[P_B]-R_{B/A}[P_A]$ and use zero initial values to obtain
  the accumulated product ratio. This proves the limiting kinetic relation under
  maintained pre-equilibrium, not an exact identity at finite interconversion
  rates.
-/

import Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ChemLean.CHRATIO

open ChemLean.Kernel

/-- 【中文】维持预均衡下，$B$ 通道的生成速率等于分支比乘以 $A$ 通道的生成速率。
    [English] Under maintained pre-equilibrium, the $B$-channel formation rate
    equals the branching ratio times the $A$-channel formation rate. -/
lemma formationRateB_eq_branching_mul (N : CurtinHammettNetwork) {t : ℝ}
    (ht : 0 ≤ t) :
    formationRateB N t = branchingRatio N * formationRateA N t := by
  unfold formationRateB formationRateA branchingRatio
  rw [N.maintainedPreEquilibrium t ht]
  have hkA : N.kA ≠ 0 := ne_of_gt N.kA_pos
  field_simp [hkA]

/-- 【中文】分支比严格为正，因为 $k_A,k_B,q_{AB},q_{BA}$ 都严格为正。
    [English] The branching ratio is strictly positive because $k_A,k_B,q_{AB},q_{BA}$
    are all strictly positive. -/
lemma branchingRatio_pos (N : CurtinHammettNetwork) : 0 < branchingRatio N :=
  mul_pos (div_pos N.kB_pos N.kA_pos) N.preEquilibrium.K_eq_pos

/-- 【中文】累积产物满足 $[P_B](t)=R_{B/A}[P_A](t)$。证明使用零导数恒为常数定理，
    不是定义展开。
    [English] The accumulated products satisfy
    $[P_B](t)=R_{B/A}[P_A](t)$. The proof uses the interval zero-derivative
    mean-value theorem and is not a definitional unfolding. -/
lemma product_balance (N : CurtinHammettNetwork) {t : ℝ} (ht : 0 ≤ t) :
    N.PB.conc t = branchingRatio N * N.PA.conc t := by
  let F : ℝ → ℝ := fun x => N.PB.conc x - branchingRatio N * N.PA.conc x
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt F 0 x := by
    intro x hx
    have h := (N.productRateB x hx).sub
      (HasDerivAt.const_mul (branchingRatio N) (N.productRateA x hx))
    convert h using 1
    symm
    change formationRateB N x - branchingRatio N * formationRateA N x = 0
    rw [formationRateB_eq_branching_mul N hx]
    ring
  have hderivWithin : ∀ x ∈ Set.Icc 0 t,
      HasDerivWithinAt F 0 (Set.Icc 0 t) x := by
    intro x hx
    exact (hderiv x hx.1).hasDerivWithinAt
  have hnorm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := t) (f := F) (f' := fun _ => 0) (C := 0)
    hderivWithin (by intro x _hx; simp)
  have hz : F t = 0 := by
    have hzero : F t - F 0 = 0 := by
      simpa using hnorm (x := t) (Set.right_mem_Icc.mpr ht)
    simpa [F, N.productA_initial, N.productB_initial] using hzero
  exact sub_eq_zero.mp hz

/-- 【中文】瞬时产物生成速率比同时等于两个一级速率之比和分支比；要求
    $[A](t)\ne0$ 以保证分母非零。
    [English] The instantaneous product-formation rate ratio equals both the ratio
    of the two first-order rates and the branching ratio; $[A](t)\ne0$ is required
    for a nonzero denominator. -/
lemma product_formation_rate_ratio (N : CurtinHammettNetwork) {t : ℝ}
    (ht : 0 ≤ t) (hA : N.A.conc t ≠ 0) :
    deriv N.PB.conc t / deriv N.PA.conc t =
        formationRateB N t / formationRateA N t ∧
      deriv N.PB.conc t / deriv N.PA.conc t = branchingRatio N := by
  have hden : formationRateA N t ≠ 0 :=
    mul_ne_zero (ne_of_gt N.kA_pos) hA
  rw [(N.productRateB t ht).deriv, (N.productRateA t ht).deriv]
  constructor
  · rfl
  · change formationRateB N t / formationRateA N t = branchingRatio N
    rw [formationRateB_eq_branching_mul N ht]
    exact mul_div_cancel_right₀ _ hden

/-- 【中文】在 $[P_A](t)>0$ 时，累积产物比等于分支比。
    [English] Whenever $[P_A](t)>0$, the accumulated product ratio equals the
    branching ratio. -/
lemma product_ratio (N : CurtinHammettNetwork) {t : ℝ}
    (ht : 0 ≤ t) (hpos : 0 < N.PA.conc t) :
    N.PB.conc t / N.PA.conc t = branchingRatio N := by
  rw [product_balance N ht]
  exact mul_div_cancel_right₀ _ (ne_of_gt hpos)

/-- 【中文】正分支比与正 $[P_A]$ 给出正 $[P_B]$。
    [English] A positive branching ratio and positive $[P_A]$ give positive $[P_B]$. -/
lemma productB_pos (N : CurtinHammettNetwork) {t : ℝ}
    (ht : 0 ≤ t) (hpos : 0 < N.PA.conc t) : 0 < N.PB.conc t := by
  rw [product_balance N ht]
  exact mul_pos (branchingRatio_pos N) hpos

/-- 【中文】主定理的显式字段核心：不把任何前提隐藏在结构体参数后。给定正速率常数、
    维持预均衡、两条一级产物导数律与零初值后，在 $t\ge0$ 且 $[P_A](t)>0$ 时得到卡片
    的累积产物比公式。
    [English] Explicit-field core of the primary theorem: no premise is hidden
    behind a structure parameter. Given positive rate constants, maintained
    pre-equilibrium, the two first-order product derivative laws, and zero initial
    values, the card's accumulated product-ratio formula follows for $t\ge0$ and
    $[P_A](t)>0$. -/
lemma curtin_hammett_product_ratio_core
    (P : PreEquilibriumApprox) (kA kB : ℝ) (hkA : 0 < kA) (hkB : 0 < kB)
    (A B PA PB : ConcentrationTrajectory)
    (hpre : ∀ t : ℝ, 0 ≤ t → B.conc t = P.K_eq * A.conc t)
    (hPA : ∀ t : ℝ, 0 ≤ t → HasDerivAt PA.conc (kA * A.conc t) t)
    (hPB : ∀ t : ℝ, 0 ≤ t → HasDerivAt PB.conc (kB * B.conc t) t)
    (hPA0 : PA.conc 0 = 0) (hPB0 : PB.conc 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < PA.conc t) :
    PB.conc t / PA.conc t = (kB / kA) * P.K_eq := by
  let N : CurtinHammettNetwork :=
    { preEquilibrium := P
      kA := kA
      kB := kB
      kA_pos := hkA
      kB_pos := hkB
      A := A
      B := B
      PA := PA
      PB := PB
      maintainedPreEquilibrium := hpre
      productRateA := hPA
      productRateB := hPB
      productA_initial := hPA0
      productB_initial := hPB0 }
  simpa [N, branchingRatio] using product_ratio N ht hpos

end ChemLean.CHRATIO
