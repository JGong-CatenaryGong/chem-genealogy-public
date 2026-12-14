/-
  【中文】非平凡性、严格衰减与零总浓度边界的可机械检查见证。
  [English] Mechanically checkable witnesses for non-vacuity, strict decay, and
  the zero-total-concentration boundary.
-/
import Proofs.Relaxation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ChemLean.REVFIRST

noncomputable section

/-- 【中文】若初始浓度严格高于平衡且 $t>0$，则显式解严格位于平衡与初始值之间。
[English] If the initial concentration is strictly above equilibrium and $t>0$,
the explicit solution lies strictly between equilibrium and the initial value. -/
theorem equilibrium_lt_explicitA_of_lt (M : ReversibleFirstOrderModel)
    {t : ℝ} (hinit : equilibriumA M.kf M.kr M.ctot < M.a0) (ht : 0 < t) :
    equilibriumA M.kf M.kr M.ctot < explicitA M.kf M.kr M.ctot M.a0 t ∧
      explicitA M.kf M.kr M.ctot M.a0 t < M.a0 := by
  have hrate := relaxationRate_pos M
  have hdev := deviation_eq M t
  have hpos : 0 < (M.a0 - equilibriumA M.kf M.kr M.ctot) *
      Real.exp (-(relaxationRate M.kf M.kr) * t) :=
    mul_pos (sub_pos.mpr hinit) (Real.exp_pos _)
  have hlt : (M.a0 - equilibriumA M.kf M.kr M.ctot) *
      Real.exp (-(relaxationRate M.kf M.kr) * t) <
      M.a0 - equilibriumA M.kf M.kr M.ctot := by
    apply mul_lt_of_lt_one_right (sub_pos.mpr hinit)
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hrate) ht
  constructor <;> linarith

/-- 【中文】用于非空性检查的具体模型：$k_f=k_r=1$、$C_{tot}=C_A(0)=2$。
[English] Concrete model used for the non-vacuity check:
$k_f=k_r=1$ and $C_{tot}=C_A(0)=2$. -/
def unitRateModel : ReversibleFirstOrderModel where
  kf := 1
  kr := 1
  ctot := 2
  a0 := 2
  kf_pos := by norm_num
  kr_pos := by norm_num
  ctot_nonneg := by norm_num
  a0_nonneg := by norm_num
  a0_le_ctot := by norm_num

/-- 【中文】具体非空模型 $k_f=k_r=1$、$C_{tot}=2$、$C_A(0)=2$ 在 $t=1$ 时
严格介于平衡浓度 $1$ 与初始浓度 $2$ 之间，说明主定理非空且结论非平凡。
[English] The concrete non-vacuous model $k_f=k_r=1$, $C_{tot}=2$,
$C_A(0)=2$ lies strictly between its equilibrium concentration $1$ and its
initial concentration $2$ at $t=1$, showing non-vacuity and a nontrivial
conclusion. -/
theorem concrete_model_nontrivial :
    equilibriumA unitRateModel.kf unitRateModel.kr unitRateModel.ctot <
        explicitA unitRateModel.kf unitRateModel.kr unitRateModel.ctot
          unitRateModel.a0 1 ∧
      explicitA unitRateModel.kf unitRateModel.kr unitRateModel.ctot
          unitRateModel.a0 1 < unitRateModel.a0 := by
  have hinit : equilibriumA 1 1 2 < (2 : ℝ) := by
    norm_num [equilibriumA, relaxationRate]
  exact equilibrium_lt_explicitA_of_lt unitRateModel hinit (by norm_num)

/-- 【中文】边界检查：$C_{tot}=0$ 时两个平衡浓度都为零，因此平衡浓度比需要
额外的 $C_{tot}>0$ 条件。
[English] Boundary check: when $C_{tot}=0$, both equilibrium concentrations
vanish, so the equilibrium concentration ratio requires the additional
condition $C_{tot}>0$. -/
theorem zero_total_equilibrium :
    equilibriumA 1 1 0 = 0 ∧ equilibriumB 1 1 0 = 0 := by
  norm_num [equilibriumA, equilibriumB, relaxationRate]

end

end ChemLean.REVFIRST
