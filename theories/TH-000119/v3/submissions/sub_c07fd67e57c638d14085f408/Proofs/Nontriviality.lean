import Proofs.Main
import Mathlib.Tactic.NormNum

namespace Clapeyron

open ChemLean.Kernel

noncomputable section

/-- Positive mathematical constants used only by the concrete witnesses.
仅用于具体见证的正数学常数，不是物理常数的数值主张。 -/
def witnessConstants : PhysicalConstants where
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

/-- A nonconstant pressure curve with slope 2.
斜率为 2 的非常数压力曲线。 -/
def witnessPressure (t : ℝ) : ℝ := 2 * t

/-- A vapor-phase witness with S=1 and V=1/2.
熵为 1、体积为 1/2 的蒸气相见证。 -/
def witnessVapor : PhaseAlongCurve witnessPressure where
  chemicalPotential := fun t q => -t + (1 / 2 : ℝ) * q
  entropy := fun _ => 1
  volume := fun _ => 1 / 2
  hasDerivAt_chemicalPotential := by
    intro T slope hp
    convert (hasDerivAt_id T).neg.add (hp.const_mul (1 / 2 : ℝ)) using 1
    · ext t
      rfl

/-- A liquid-phase witness with constant zero chemical potential, S=0 and V=0.
化学势恒为零、熵为 0、体积为 0 的液相见证。 -/
def witnessLiquid : PhaseAlongCurve witnessPressure where
  chemicalPotential := fun _ _ => 0
  entropy := fun _ => 0
  volume := fun _ => 0
  hasDerivAt_chemicalPotential := by
    intro T slope hp
    simpa using (hasDerivAt_const T (0 : ℝ))

theorem witnessPressure_deriv (T : ℝ) : HasDerivAt witnessPressure 2 T := by
  convert (hasDerivAt_id T).const_mul (2 : ℝ) using 1
  · ext t
    rfl
  · norm_num

theorem witnessCoexistence :
    Coexistence witnessVapor.chemicalPotential witnessLiquid.chemicalPotential witnessPressure := by
  intro t
  change -t + (1 / 2 : ℝ) * (2 * t) = 0
  ring

theorem witnessVolumeChange_ne : volumeChange witnessVapor witnessLiquid 1 ≠ 0 := by
  norm_num [volumeChange, witnessVapor, witnessLiquid]

/-- The primary theorem is instantiated at a nonzero slope, not merely at a trivial model.
主定理在非零斜率模型上实例化，而非仅在平凡模型上检查。 -/
theorem witness_clapeyron_slope :
    (2 : ℝ) = entropyChange witnessVapor witnessLiquid 1 /
      volumeChange witnessVapor witnessLiquid 1 :=
  clapeyron_slope witnessVapor witnessLiquid (witnessPressure_deriv 1)
    witnessCoexistence witnessVolumeChange_ne

theorem witness_phase_nonempty : Nonempty (PhaseAlongCurve witnessPressure) :=
  ⟨witnessVapor⟩

/-- The ideal-vapor approximation yields a nonzero logarithmic derivative in the witness.
见证中的理想蒸气近似产生非零对数导数。 -/
theorem witness_vapor_pressure_log_derivative :
    HasDerivAt (fun t => Real.log (witnessPressure t)) 1 1 := by
  have h := vapor_pressure_log_derivative witnessConstants witnessVapor witnessLiquid
    (T := 1) (slope := 2) (H := 1) (witnessPressure_deriv 1) witnessCoexistence
    (by norm_num [entropyChange, witnessVapor, witnessLiquid])
    (by norm_num [volumeChange, witnessVapor, witnessLiquid, witnessConstants, witnessPressure])
    (by norm_num) (by norm_num [witnessPressure])
  simpa [witnessConstants] using h

/-- A positive pressure trajectory solving the constant-H logarithmic differential equation.
满足恒定 H 对数微分方程的正压力轨迹。 -/
noncomputable def integratedWitnessPressure (t : ℝ) : ℝ := Real.exp (-(t⁻¹))

theorem integratedWitness_log_derivative (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (integratedWitnessPressure x))
      (1 / (witnessConstants.R * t ^ 2)) t := by
  convert ((hasDerivAt_id t).inv (ne_of_gt ht)).neg using 1
  · ext x
    simp [integratedWitnessPressure]
  · simp [witnessConstants, div_eq_mul_inv]

/-- The integrated theorem gives the nonzero value 1/2 between T₁=1 and T₂=2.
积分定理在 T₁=1、T₂=2 之间给出非零值 1/2。 -/
theorem witness_integrated_vapor_pressure :
    Real.log (integratedWitnessPressure 2 / integratedWitnessPressure 1) = 1 / 2 := by
  have h := constant_enthalpy_vapor_pressure witnessConstants integratedWitnessPressure
    1 1 2 (Set.Ioi 0) isOpen_Ioi (convex_Ioi 0).isPreconnected
    (fun _ ht => ht) (by norm_num) (by norm_num) (Real.exp_pos _) (Real.exp_pos _)
    (fun t ht => integratedWitness_log_derivative t ht)
  rw [h]
  norm_num [witnessConstants]

end

end Clapeyron
