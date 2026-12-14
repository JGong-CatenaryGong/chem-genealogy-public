/-
  ChemLean.REVFIRST — Reversible First-Order Reaction Relaxation
  Statement layer.

  【中文】主定理 `ChemLean.REVFIRST.reversibleFirstOrderRelaxation` 把理论卡的
  显式轨迹、$A+B$ 守恒、经典解唯一性、非负性保持、指数极限与一个弛豫时间后的
  $e^{-1}$ 衰减组装起来。第二主定理
  `ChemLean.REVFIRST.reversibleFirstOrderEquilibrium` 给出平衡浓度和、正逆速率相等、
  非零平衡与浓度比（以 $C_{tot}>0$ 为显式条件）、初始浓度及 $t=0$ 净速率。

  [English] The primary theorem `ChemLean.REVFIRST.reversibleFirstOrderRelaxation`
  assembles the card's explicit trajectory, conservation of $A+B$, uniqueness of the
  classical solution, preservation of nonnegativity, exponential limit, and the
  $e^{-1}$ reduction after one relaxation time. The second main theorem
  `ChemLean.REVFIRST.reversibleFirstOrderEquilibrium` gives the equilibrium sum,
  equality of forward and reverse rates, nonzero equilibrium and the concentration
  ratio under the explicit condition $C_{tot}>0$, initial concentrations, and the
  net rate at $t=0$.
-/
import Proofs

namespace ChemLean.REVFIRST

open Filter
open scoped Topology

noncomputable section

/-- 【中文】**主定理：可逆一阶反应弛豫。** 对显式模型 $M$：
1. $A,B$ 轨迹分别为
   $C_A^{eq}+[C_A(0)-C_A^{eq}]e^{-\\lambda t}$ 与 $C_{tot}-C_A(t)$；
2. $A$ 轨迹满足初值与微分方程，且任何同初值、同方程的经典解都等于它；
3. 对 $t\\ge0$，两浓度保持非负、不超过总浓度，且总和恒为 $C_{tot}$；
4. 偏离平衡的量按指数趋于零；
5. 经过 $\\tau=(k_f+k_r)^{-1}$ 后，偏离量乘以 $e^{-1}$。
[English] **Primary theorem: reversible first-order reaction relaxation.** For the
explicit model $M$:
1. the $A,B$ trajectories are
   $C_A^{eq}+[C_A(0)-C_A^{eq}]e^{-\\lambda t}$ and $C_{tot}-C_A(t)$;
2. the $A$ trajectory satisfies the initial condition and differential equation,
   and every classical solution with the same initial value and equation equals it;
3. for $t\\ge0$, both concentrations remain nonnegative and at most $C_{tot}$, and
   their sum is constantly $C_{tot}$;
4. the deviation from equilibrium tends to zero exponentially;
5. after $\\tau=(k_f+k_r)^{-1}$, the deviation is multiplied by $e^{-1}$. -/
theorem reversibleFirstOrderRelaxation (M : ReversibleFirstOrderModel) :
    (∀ t, (aTrajectory M).conc t =
        equilibriumA M.kf M.kr M.ctot +
          (M.a0 - equilibriumA M.kf M.kr M.ctot) *
            Real.exp (-(relaxationRate M.kf M.kr) * t) ∧
      (bTrajectory M).conc t = M.ctot - (aTrajectory M).conc t) ∧
    IsReversibleFirstOrderSolution M.kf M.kr M.ctot M.a0 (aTrajectory M) ∧
    (∀ CA : ChemLean.Kernel.ConcentrationTrajectory,
      IsReversibleFirstOrderSolution M.kf M.kr M.ctot M.a0 CA →
        CA.conc = explicitA M.kf M.kr M.ctot M.a0) ∧
    (∀ t, 0 ≤ t →
      0 ≤ (aTrajectory M).conc t ∧
      (aTrajectory M).conc t ≤ M.ctot ∧
      0 ≤ (bTrajectory M).conc t ∧
      (bTrajectory M).conc t ≤ M.ctot ∧
      (aTrajectory M).conc t + (bTrajectory M).conc t = M.ctot) ∧
    Tendsto (fun t => (aTrajectory M).conc t - equilibriumA M.kf M.kr M.ctot)
      atTop (𝓝 0) ∧
    ((aTrajectory M).conc (relaxationTime M.kf M.kr) -
        equilibriumA M.kf M.kr M.ctot =
      (M.a0 - equilibriumA M.kf M.kr M.ctot) * Real.exp (-1)) := by
  refine ⟨?_, explicitA_isSolution M, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨rfl, rfl⟩
  · intro CA hCA
    exact eq_explicitA_of_isSolution M hCA
  · intro t ht
    exact ⟨explicitA_nonneg M ht, explicitA_le_ctot M ht,
      explicitB_nonneg M ht, explicitB_le_ctot M ht,
      explicit_conservation M t⟩
  · exact tendsto_deviation_zero M
  · exact deviation_at_relaxationTime M

/-- 【中文】**平衡与初始速率定理。** 平衡浓度之和为 $C_{tot}$，正逆速率相等；
若 $C_{tot}>0$，则两平衡浓度严格为正且
$C_B^{eq}/C_A^{eq}=k_f/k_r$。显式轨迹满足初始浓度，并在 $t=0$ 给出净速率
$-k_fC_A(0)+k_rC_B(0)$。
[English] **Equilibrium and initial-rate theorem.** The equilibrium concentrations
sum to $C_{tot}$ and the forward and reverse rates are equal. If $C_{tot}>0$, both
equilibrium concentrations are strictly positive and
$C_B^{eq}/C_A^{eq}=k_f/k_r$. The explicit trajectory satisfies the initial
concentrations and gives the net rate $-k_fC_A(0)+k_rC_B(0)$ at $t=0$. -/
theorem reversibleFirstOrderEquilibrium (M : ReversibleFirstOrderModel) :
    equilibriumA M.kf M.kr M.ctot + equilibriumB M.kf M.kr M.ctot = M.ctot ∧
    M.kf * equilibriumA M.kf M.kr M.ctot =
      M.kr * equilibriumB M.kf M.kr M.ctot ∧
    (0 < M.ctot →
      0 < equilibriumA M.kf M.kr M.ctot ∧
      0 < equilibriumB M.kf M.kr M.ctot ∧
      equilibriumB M.kf M.kr M.ctot / equilibriumA M.kf M.kr M.ctot =
        M.kf / M.kr) ∧
    (aTrajectory M).conc 0 = M.a0 ∧
    (bTrajectory M).conc 0 = M.ctot - M.a0 ∧
    (netRateLaw M).rate 0 = -M.kf * M.a0 + M.kr * (M.ctot - M.a0) := by
  refine ⟨equilibrium_sum M, equilibrium_rates_eq M, ?_, ?_, ?_, netRateLaw_zero M⟩
  · intro hctot
    exact ⟨(equilibrium_pos M hctot).1, (equilibrium_pos M hctot).2,
      equilibrium_ratio M hctot⟩
  · simpa only [aTrajectory, concentrationTrajectory] using explicitA_zero M
  · simpa only [bTrajectory, concentrationTrajectory] using explicitB_zero M

end

end ChemLean.REVFIRST
