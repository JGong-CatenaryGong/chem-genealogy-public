/-
  Theory TH-000121 — van der Waals Equation and Critical-Point Constants
  Concrete checks.

  This module instantiates the general critical-point theorem at the witness
  parameters `a = 1`, `b = 1`, and `R = 1` (all other kernel physical constants
  set to `1`).  It verifies that the critical point is attained with
  `V_c = 3`, `T_c = 8/27`, `p_c = 1/27`, that both pressure derivatives vanish
  there, and that `Z_c = 3/8`.  These are concrete evaluable consequences of the
  main theorem, not definitional restatements.

  理论卡 TH-000121 —— van der Waals状态方程与临界点常数，具体检查。

  本模块把一般临界点定理实例化到见证参数 `a = 1`、`b = 1`、`R = 1`
  （其余 kernel 物理常数均取 `1`）。它验证临界点为 `V_c = 3`、`T_c = 8/27`、
  `p_c = 1/27`，压力的一阶与二阶导数在该点为 0，且 `Z_c = 3/8`。这些都是主定理的
  具体可计算推论，而不是定义展开。
-/
import Proofs.Core
import Mathlib.Tactic.NormNum

noncomputable section

namespace VDW

open ChemLean.Kernel

/-- A concrete `PhysicalConstants` witness with every constant equal to `1`.
Used only to evaluate the critical constants at rational values.

所有物理常数均取 `1` 的具体 `PhysicalConstants` 见证，仅用于在有理数处计算
临界常数。 -/
def unitConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- In the witness model `V_c = 3`. 在见证模型中 `V_c = 3`。 -/
theorem witness_critical_volume : criticalVolume 1 = 3 := by
  unfold criticalVolume
  norm_num

/-- In the witness model `T_c = 8/27`. 在见证模型中 `T_c = 8/27`。 -/
theorem witness_critical_temperature :
    criticalTemperature unitConstants 1 1 = 8 / 27 := by
  unfold criticalTemperature unitConstants
  norm_num

/-- In the witness model `p_c = 1/27`. 在见证模型中 `p_c = 1/27`。 -/
theorem witness_critical_pressure : criticalPressure 1 1 = 1 / 27 := by
  unfold criticalPressure
  norm_num

/-- In the witness model the point `(V, T) = (3, 8/27)` is a genuine critical
point: positive temperature, physical domain, and vanishing first and second
pressure derivatives.

在见证模型中，`(V, T) = (3, 8/27)` 是真正的临界点：温度为正、位于物理域，
且压力的一阶与二阶导数均为零。 -/
theorem witness_isCriticalPoint :
    IsCriticalPoint unitConstants 1 1 (8 / 27) 3 := by
  have h := isCriticalPoint_critical unitConstants (a := 1) (b := 1)
    (by norm_num) (by norm_num)
  simpa [criticalTemperature, criticalVolume, unitConstants] using h

/-- In the witness model the first pressure derivative at the critical point
vanishes. 在见证模型中，临界点处压力的一阶导数为零。 -/
theorem witness_first_derivative_zero :
    deriv (fun V => vdWPressure unitConstants 1 1 (8 / 27) V) 3 = 0 := by
  have h := (witness_isCriticalPoint).2.2.1
  simpa using h

/-- In the witness model the second pressure derivative at the critical point
vanishes. 在见证模型中，临界点处压力的二阶导数为零。 -/
theorem witness_second_derivative_zero :
    deriv (deriv (fun V => vdWPressure unitConstants 1 1 (8 / 27) V)) 3 = 0 := by
  have h := (witness_isCriticalPoint).2.2.2
  simpa using h

/-- In the witness model the pressure at the critical constants is `1/27`.
在见证模型中，临界常数处的压力为 `1/27`。 -/
theorem witness_pressure_at_critical :
    vdWPressure unitConstants 1 1 (8 / 27) 3 = 1 / 27 := by
  have h := vdWPressure_at_critical unitConstants (a := 1) (b := 1)
    (by norm_num) (by norm_num)
  simpa [criticalTemperature, criticalVolume, criticalPressure, unitConstants] using h

/-- The witness model has `Z_c = 3/8`, so the claimed universal value is
attained by a concrete van der Waals model.

见证模型满足 `Z_c = 3/8`，因此所断言的普适值被一个具体 van der Waals 模型取到。 -/
theorem witness_Zc : criticalCompressibilityFactor unitConstants 1 1 = 3 / 8 :=
  vdw_critical_compressibility_factor unitConstants (a := 1) (b := 1)
    (by norm_num) (by norm_num)

/-- The witness model's `Z_c` is not zero, so the result is not a vacuous
zero-value identity.

见证模型的 `Z_c` 不为零，因此该结果不是空洞的零值恒等式。 -/
theorem witness_Zc_ne_zero : criticalCompressibilityFactor unitConstants 1 1 ≠ 0 := by
  rw [witness_Zc]
  norm_num

/-- The witness critical volume lies strictly inside the physical domain
`V_m > b`. 见证临界体积严格位于物理域 `V_m > b` 内。 -/
theorem witness_criticalVolume_gt_one : 1 < criticalVolume 1 := by
  unfold criticalVolume
  norm_num

/-- The product and pressure forms of the equation agree at the witness
critical state. 在见证临界态处，方程的乘积形式与压力形式一致。 -/
theorem witness_equation_iff_pressure :
    vdWEquation unitConstants 1 1 (1 / 27) (8 / 27) 3 ↔
      (1 / 27 : ℝ) = vdWPressure unitConstants 1 1 (8 / 27) 3 := by
  apply vdWEquation_iff_pressure
  norm_num

end VDW
