/-
  【中文】平衡代数、守恒、初始净速率与弛豫时间的基本引理。
  [English] Elementary lemmas for equilibrium algebra, conservation, the initial
  net rate, and the relaxation time.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChemLean.REVFIRST

open scoped Topology

noncomputable section

/-- 【中文】正速率常数使总弛豫速率为正。
[English] Positive rate constants make the total relaxation rate positive. -/
theorem relaxationRate_pos (M : ReversibleFirstOrderModel) :
    0 < relaxationRate M.kf M.kr :=
  add_pos M.kf_pos M.kr_pos

/-- 【中文】平衡浓度之和为总浓度。
[English] The equilibrium concentrations sum to the total concentration. -/
theorem equilibrium_sum (M : ReversibleFirstOrderModel) :
    equilibriumA M.kf M.kr M.ctot + equilibriumB M.kf M.kr M.ctot = M.ctot := by
  have hrate : relaxationRate M.kf M.kr ≠ 0 := ne_of_gt (relaxationRate_pos M)
  simp only [equilibriumA, equilibriumB, ← add_div]
  field_simp [hrate]
  simp only [relaxationRate]
  ring

/-- 【中文】平衡时正向与逆向速率相等。
[English] Forward and reverse rates are equal at equilibrium. -/
theorem equilibrium_rates_eq (M : ReversibleFirstOrderModel) :
    M.kf * equilibriumA M.kf M.kr M.ctot =
      M.kr * equilibriumB M.kf M.kr M.ctot := by
  have hrate : relaxationRate M.kf M.kr ≠ 0 := ne_of_gt (relaxationRate_pos M)
  simp only [equilibriumA, equilibriumB]
  field_simp [hrate]

/-- 【中文】总浓度严格为正时，两个平衡浓度均严格为正。
[English] When total concentration is strictly positive, both equilibrium
concentrations are strictly positive. -/
theorem equilibrium_pos (M : ReversibleFirstOrderModel) (hctot : 0 < M.ctot) :
    0 < equilibriumA M.kf M.kr M.ctot ∧
      0 < equilibriumB M.kf M.kr M.ctot := by
  exact ⟨div_pos (mul_pos M.kr_pos hctot) (relaxationRate_pos M),
    div_pos (mul_pos M.kf_pos hctot) (relaxationRate_pos M)⟩

/-- 【中文】总浓度严格为正时，平衡浓度比等于正逆速率常数之比。
[English] When total concentration is strictly positive, the equilibrium
concentration ratio equals the forward/reverse rate-constant ratio. -/
theorem equilibrium_ratio (M : ReversibleFirstOrderModel) (hctot : 0 < M.ctot) :
    equilibriumB M.kf M.kr M.ctot / equilibriumA M.kf M.kr M.ctot =
      M.kf / M.kr := by
  have hrate : relaxationRate M.kf M.kr ≠ 0 := ne_of_gt (relaxationRate_pos M)
  have hkf : M.kf ≠ 0 := ne_of_gt M.kf_pos
  have hkr : M.kr ≠ 0 := ne_of_gt M.kr_pos
  have hctot_ne : M.ctot ≠ 0 := ne_of_gt hctot
  simp only [equilibriumA, equilibriumB]
  field_simp [hrate, hkf, hkr, hctot_ne]

/-- 【中文】显式解在 $t=0$ 回到初始浓度。
[English] The explicit solution returns the initial concentration at $t=0$. -/
theorem explicitA_zero (M : ReversibleFirstOrderModel) :
    explicitA M.kf M.kr M.ctot M.a0 0 = M.a0 := by
  simp only [explicitA, mul_zero, Real.exp_zero, mul_one]
  ring

/-- 【中文】显式解在 $t=0$ 给出 $C_B(0)=C_{tot}-C_A(0)$。
[English] At $t=0$ the explicit solution gives
$C_B(0)=C_{tot}-C_A(0)$. -/
theorem explicitB_zero (M : ReversibleFirstOrderModel) :
    explicitB M.kf M.kr M.ctot M.a0 0 = M.ctot - M.a0 := by
  rw [explicitB, explicitA_zero]

/-- 【中文】显式轨迹在每一时刻满足 $A+B$ 守恒。
[English] The explicit trajectories conserve $A+B$ at every time. -/
theorem explicit_conservation (M : ReversibleFirstOrderModel) (t : ℝ) :
    explicitA M.kf M.kr M.ctot M.a0 t +
      explicitB M.kf M.kr M.ctot M.a0 t = M.ctot := by
  simp only [explicitB]
  ring

/-- 【中文】$t=0$ 时 kernel 净速率定律给出理论卡中的净速率。
[English] At $t=0$ the kernel net-rate law gives the net rate stated by the
theory card. -/
theorem netRateLaw_zero (M : ReversibleFirstOrderModel) :
    (netRateLaw M).rate 0 = -M.kf * M.a0 + M.kr * (M.ctot - M.a0) := by
  simp only [netRateLaw, aTrajectory, bTrajectory, concentrationTrajectory,
    explicitB, explicitA, netRate]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- 【中文】弛豫时间严格为正。
[English] The relaxation time is strictly positive. -/
theorem relaxationTime_pos (M : ReversibleFirstOrderModel) :
    0 < relaxationTime M.kf M.kr :=
  inv_pos.mpr (relaxationRate_pos M)

/-- 【中文】偏离平衡的量精确等于初始偏离乘以指数衰减因子。
[English] The deviation from equilibrium is exactly the initial deviation
times the exponential decay factor. -/
theorem deviation_eq (M : ReversibleFirstOrderModel) (t : ℝ) :
    explicitA M.kf M.kr M.ctot M.a0 t - equilibriumA M.kf M.kr M.ctot =
      (M.a0 - equilibriumA M.kf M.kr M.ctot) *
        Real.exp (-(relaxationRate M.kf M.kr) * t) := by
  simp only [explicitA]
  ring

/-- 【中文】在一个弛豫时间 $\\tau$ 后，偏离量乘以 $e^{-1}$。
[English] After one relaxation time $\\tau$, the deviation is multiplied by
$e^{-1}$. -/
theorem deviation_at_relaxationTime (M : ReversibleFirstOrderModel) :
    explicitA M.kf M.kr M.ctot M.a0 (relaxationTime M.kf M.kr) -
        equilibriumA M.kf M.kr M.ctot =
      (M.a0 - equilibriumA M.kf M.kr M.ctot) * Real.exp (-1) := by
  rw [deviation_eq]
  have hrate : relaxationRate M.kf M.kr ≠ 0 := ne_of_gt (relaxationRate_pos M)
  have hexp : -(relaxationRate M.kf M.kr) * relaxationTime M.kf M.kr = -1 := by
    unfold relaxationTime
    field_simp [hrate]
  rw [hexp]

/-- 【中文】$t\\ge0$ 时偏离的绝对值不超过初始偏离的绝对值。
[English] For $t\\ge0$, the absolute deviation is bounded by the absolute
initial deviation. -/
theorem abs_deviation_le_initial (M : ReversibleFirstOrderModel) {t : ℝ}
    (ht : 0 ≤ t) :
    |explicitA M.kf M.kr M.ctot M.a0 t - equilibriumA M.kf M.kr M.ctot| ≤
      |M.a0 - equilibriumA M.kf M.kr M.ctot| := by
  rw [deviation_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [Real.exp_le_one_iff]
  have hrate := relaxationRate_pos M
  nlinarith

end

end ChemLean.REVFIRST
