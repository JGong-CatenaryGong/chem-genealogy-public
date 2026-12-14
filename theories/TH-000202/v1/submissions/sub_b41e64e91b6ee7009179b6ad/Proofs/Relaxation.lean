/-
  【中文】显式解的微分方程验证、经典解唯一性、非负性保持与指数极限。
  [English] Verification of the differential equation for the explicit solution,
  uniqueness of the classical solution, preservation of nonnegativity, and the
  exponential limit.
-/
import Proofs.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChemLean.REVFIRST

open Filter
open scoped Topology

noncomputable section

/-- 【中文】显式 $A$ 解满足理论卡的微分方程。
[English] The explicit $A$ solution satisfies the differential equation of the
theory card. -/
theorem hasDerivAt_explicitA (M : ReversibleFirstOrderModel) (t : ℝ) :
    HasDerivAt (explicitA M.kf M.kr M.ctot M.a0)
      (-M.kf * explicitA M.kf M.kr M.ctot M.a0 t +
        M.kr * (M.ctot - explicitA M.kf M.kr M.ctot M.a0 t)) t := by
  have hrate : relaxationRate M.kf M.kr ≠ 0 := ne_of_gt (relaxationRate_pos M)
  have hexp : HasDerivAt
      (fun s : ℝ => Real.exp (-(relaxationRate M.kf M.kr) * s))
      (Real.exp (-(relaxationRate M.kf M.kr) * t) *
        (-(relaxationRate M.kf M.kr))) t :=
    (hasDerivAt_const_mul (-(relaxationRate M.kf M.kr)) (x := t)).exp
  have h := (hasDerivAt_const t (equilibriumA M.kf M.kr M.ctot)).add
    (hexp.const_mul (M.a0 - equilibriumA M.kf M.kr M.ctot))
  apply h.congr_deriv
  simp only [zero_add]
  simp only [explicitA, equilibriumA, relaxationRate]
  dsimp [relaxationRate] at hrate
  field_simp [hrate]
  ring

/-- 【中文】由守恒得到的显式 $B$ 解满足反向动力学
$\\dot C_B=k_fC_A-k_rC_B$。
[English] The explicit $B$ solution obtained from conservation satisfies the
reverse kinetics $\\dot C_B=k_fC_A-k_rC_B$. -/
theorem hasDerivAt_explicitB (M : ReversibleFirstOrderModel) (t : ℝ) :
    HasDerivAt (explicitB M.kf M.kr M.ctot M.a0)
      (M.kf * explicitA M.kf M.kr M.ctot M.a0 t -
        M.kr * explicitB M.kf M.kr M.ctot M.a0 t) t := by
  have h := (hasDerivAt_const t M.ctot).sub (hasDerivAt_explicitA M t)
  apply h.congr_deriv
  simp only [explicitB]
  ring

/-- 【中文】显式 $A$ 轨迹确实是一个经典解。
[English] The explicit $A$ trajectory is indeed a classical solution. -/
theorem explicitA_isSolution (M : ReversibleFirstOrderModel) :
    IsReversibleFirstOrderSolution M.kf M.kr M.ctot M.a0 (aTrajectory M) := by
  constructor
  · simpa only [aTrajectory, concentrationTrajectory] using explicitA_zero M
  · intro t
    simpa only [aTrajectory, concentrationTrajectory] using hasDerivAt_explicitA M t

/-- 【中文】任何满足同一初值和同一微分方程的经典 $A$ 轨迹都等于显式解。
证明使用积分因子 $(C_A-C_A^{eq})e^{\\lambda t}$ 的导数为零。
[English] Every classical $A$ trajectory with the same initial value and the
same differential equation equals the explicit solution. The proof uses the
integrating factor $(C_A-C_A^{eq})e^{\\lambda t}$, whose derivative is zero. -/
theorem eq_explicitA_of_isSolution (M : ReversibleFirstOrderModel)
    {CA : ChemLean.Kernel.ConcentrationTrajectory}
    (hCA : IsReversibleFirstOrderSolution M.kf M.kr M.ctot M.a0 CA) :
    CA.conc = explicitA M.kf M.kr M.ctot M.a0 := by
  rcases hCA with ⟨hCA0, hCAderiv⟩
  funext t
  let rate := relaxationRate M.kf M.kr
  let eq := equilibriumA M.kf M.kr M.ctot
  have hratepos : 0 < rate := relaxationRate_pos M
  have hrate : rate ≠ 0 := ne_of_gt hratepos
  have hRHS : ∀ s, -M.kf * CA.conc s + M.kr * (M.ctot - CA.conc s) =
      M.kr * M.ctot - rate * CA.conc s := by
    intro s
    dsimp [rate, relaxationRate]
    ring
  have hH : ∀ s, HasDerivAt
      (fun x => (CA.conc x - eq) * Real.exp (rate * x)) 0 s := by
    intro s
    have hder := hCAderiv s
    rw [hRHS s] at hder
    have he : HasDerivAt (fun x => Real.exp (rate * x))
        (Real.exp (rate * s) * rate) s :=
      (hasDerivAt_const_mul rate (x := s)).exp
    have hsub : HasDerivAt (fun x => CA.conc x - eq)
        (M.kr * M.ctot - rate * CA.conc s) s :=
      hder.sub_const eq
    have hprod := hsub.mul he
    convert hprod using 1
    have heq : M.kr * M.ctot - rate * eq = 0 := by
      dsimp [eq, equilibriumA, rate, relaxationRate]
      dsimp [rate, relaxationRate] at hrate
      field_simp [hrate]
      ring
    rw [show M.kr * M.ctot = rate * eq by linarith [heq]]
    ring
  have hdiff : Differentiable ℝ
      (fun x => (CA.conc x - eq) * Real.exp (rate * x)) :=
    fun s => (hH s).differentiableAt
  have hderiv : ∀ s,
      deriv (fun x => (CA.conc x - eq) * Real.exp (rate * x)) s = 0 :=
    fun s => (hH s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv t 0
  simp only [mul_zero, Real.exp_zero, mul_one, hCA0] at hconst
  have hprod : (CA.conc t - eq) * Real.exp (rate * t) = M.a0 - eq := hconst
  have hft : CA.conc t - eq = (M.a0 - eq) / Real.exp (rate * t) := by
    rw [eq_div_iff (Real.exp_ne_zero _)]
    simpa only [mul_comm] using hprod
  calc
    CA.conc t = eq + (CA.conc t - eq) := by ring
    _ = eq + (M.a0 - eq) / Real.exp (rate * t) := by rw [hft]
    _ = explicitA M.kf M.kr M.ctot M.a0 t := by
      dsimp [eq, rate]
      simp only [explicitA]
      have harg : -(relaxationRate M.kf M.kr) * t =
          -(relaxationRate M.kf M.kr * t) := by ring
      rw [harg]
      rw [div_eq_mul_inv, ← Real.exp_neg]

/-- 【中文】$t\\ge0$ 时显式 $A$ 浓度保持非负。
[English] For $t\\ge0$, the explicit $A$ concentration remains nonnegative. -/
theorem explicitA_nonneg (M : ReversibleFirstOrderModel) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ explicitA M.kf M.kr M.ctot M.a0 t := by
  have hrate := relaxationRate_pos M
  dsimp [relaxationRate] at hrate
  have he0 : 0 ≤ Real.exp (-(relaxationRate M.kf M.kr) * t) := Real.exp_nonneg _
  have he1 : Real.exp (-(relaxationRate M.kf M.kr) * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht
  have heq0 : 0 ≤ equilibriumA M.kf M.kr M.ctot :=
    div_nonneg (mul_nonneg M.kr_pos.le M.ctot_nonneg) hrate.le
  have hconv : explicitA M.kf M.kr M.ctot M.a0 t =
      (1 - Real.exp (-(relaxationRate M.kf M.kr) * t)) *
          equilibriumA M.kf M.kr M.ctot +
        Real.exp (-(relaxationRate M.kf M.kr) * t) * M.a0 := by
    simp only [explicitA]
    ring
  rw [hconv]
  have hcoef : 0 ≤ 1 - Real.exp (-(relaxationRate M.kf M.kr) * t) :=
    sub_nonneg.mpr he1
  nlinarith [mul_nonneg hcoef heq0, mul_nonneg he0 M.a0_nonneg]

/-- 【中文】$t\\ge0$ 时显式 $A$ 浓度不超过总浓度。
[English] For $t\\ge0$, the explicit $A$ concentration does not exceed the
total concentration. -/
theorem explicitA_le_ctot (M : ReversibleFirstOrderModel) {t : ℝ} (ht : 0 ≤ t) :
    explicitA M.kf M.kr M.ctot M.a0 t ≤ M.ctot := by
  have hrate := relaxationRate_pos M
  dsimp [relaxationRate] at hrate
  have he0 : 0 ≤ Real.exp (-(relaxationRate M.kf M.kr) * t) := Real.exp_nonneg _
  have he1 : Real.exp (-(relaxationRate M.kf M.kr) * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht
  have heqle : equilibriumA M.kf M.kr M.ctot ≤ M.ctot := by
    unfold equilibriumA relaxationRate
    apply (div_le_iff₀ hrate).2
    have hkrle : M.kr ≤ M.kf + M.kr := by linarith [M.kf_pos]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hkrle M.ctot_nonneg
  have hconv : explicitA M.kf M.kr M.ctot M.a0 t =
      (1 - Real.exp (-(relaxationRate M.kf M.kr) * t)) *
          equilibriumA M.kf M.kr M.ctot +
        Real.exp (-(relaxationRate M.kf M.kr) * t) * M.a0 := by
    simp only [explicitA]
    ring
  rw [hconv]
  have hcoef : 0 ≤ 1 - Real.exp (-(relaxationRate M.kf M.kr) * t) :=
    sub_nonneg.mpr he1
  have hterm1 := mul_le_mul_of_nonneg_left heqle hcoef
  have hterm2 := mul_le_mul_of_nonneg_left M.a0_le_ctot he0
  nlinarith

/-- 【中文】$t\\ge0$ 时显式 $B$ 浓度保持非负。
[English] For $t\\ge0$, the explicit $B$ concentration remains nonnegative. -/
theorem explicitB_nonneg (M : ReversibleFirstOrderModel) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ explicitB M.kf M.kr M.ctot M.a0 t := by
  rw [explicitB]
  exact sub_nonneg.mpr (explicitA_le_ctot M ht)

/-- 【中文】$t\\ge0$ 时显式 $B$ 浓度不超过总浓度。
[English] For $t\\ge0$, the explicit $B$ concentration does not exceed the
total concentration. -/
theorem explicitB_le_ctot (M : ReversibleFirstOrderModel) {t : ℝ} (ht : 0 ≤ t) :
    explicitB M.kf M.kr M.ctot M.a0 t ≤ M.ctot := by
  rw [explicitB]
  have hA := explicitA_nonneg M ht
  linarith

/-- 【中文】弛豫的精确指数形式蕴含 $t\\to+\\infty$ 时偏离平衡的量趋于零。
[English] The exact exponential form of relaxation implies that the deviation
from equilibrium tends to zero as $t\\to+\\infty$. -/
theorem tendsto_deviation_zero (M : ReversibleFirstOrderModel) :
    Tendsto (fun t => explicitA M.kf M.kr M.ctot M.a0 t -
      equilibriumA M.kf M.kr M.ctot) atTop (𝓝 0) := by
  have hrate := relaxationRate_pos M
  have harg : Tendsto (fun t : ℝ => -(relaxationRate M.kf M.kr) * t)
      atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
  have hexp := Real.tendsto_exp_atBot.comp harg
  have h := hexp.const_mul (M.a0 - equilibriumA M.kf M.kr M.ctot)
  simpa only [mul_zero, Function.comp_apply, deviation_eq] using h

end

end ChemLean.REVFIRST
