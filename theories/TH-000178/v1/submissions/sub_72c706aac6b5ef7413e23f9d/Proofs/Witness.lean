import Statements
import Mathlib.Tactic.NormNum

/-!
# A concrete ideal-gas witness and nontriviality checks

The witness uses coherent-SI numerical values `R = T = 1`, `f(P) = P`,
`μ(P) = log P`, and `Vm(P) = 1/P`.  It verifies every field of
`PureGasIsotherm`, including the one-sided low-pressure limit.  At reference
pressure `P° = 1`, evaluating activity at `P = 2` gives `a = 2`, so the
formalized model is inhabited and the activity nonconstancy claim is realized.
-/

namespace ACT

open ChemLean.Kernel
open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

/-- A fully explicit ideal-gas model satisfying all isotherm premises. -/
def idealGasIsotherm : PureGasIsotherm where
  R := 1
  T := 1
  R_pos := by norm_num
  T_pos := by norm_num
  mu := Real.log
  fugacity := fun P : ℝ => P
  molarVolume := fun P : ℝ => 1 / P
  fugacity_pos := by
    intro P hP
    exact hP
  molarVolume_deriv := by
    intro P hP
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hP)
  fugacity_differential := by
    intro P _hP
    have hfun :
        (fun p : ℝ => Real.log p - (1 : ℝ) * 1 * Real.log ((fun q : ℝ => q) p)) =
        (fun _ : ℝ => 0) := by
      funext p
      simp
    rw [hfun]
    exact hasDerivAt_const P 0
  lowPressure_limit := by
    have heq : (fun p : ℝ => p / p) =ᶠ[𝓝[>] 0] (fun _ : ℝ => 1) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact div_self (ne_of_gt hp)
    exact Tendsto.congr' heq.symm tendsto_const_nhds

/-- The pure-gas isotherm interface is inhabited by the explicit ideal-gas model. -/
theorem pureGasIsotherm_nonempty : Nonempty PureGasIsotherm :=
  ⟨idealGasIsotherm⟩

/-- The witness has $Z(P)=1$ at every positive pressure. -/
theorem idealGasIsotherm_Z_eq_one {P : ℝ} (hP : 0 < P) :
    idealGasIsotherm.Z P = 1 := by
  change P * (1 / P) / (1 * 1) = 1
  field_simp [ne_of_gt hP]

/-- The witness's residual integrand vanishes at every real value (including the
inert endpoint value at zero), which makes the required convergence immediate. -/
theorem idealGasIsotherm_residualIntegrand_eq_zero :
    idealGasIsotherm.residualIntegrand = fun _ : ℝ => 0 := by
  funext P
  by_cases hP : P = 0
  · subst P
    simp [residualVolumeIntegrand]
  · have hZ : idealGasIsotherm.Z P = 1 := by
      change P * (1 / P) / (1 * 1) = 1
      field_simp [hP]
    simp [residualVolumeIntegrand, hZ]

/-- Interval integrability of the witness's residual-volume integrand. -/
theorem idealGasIsotherm_intervalIntegrable {P : ℝ} (_hP : 0 < P) :
    IntervalIntegrable idealGasIsotherm.residualIntegrand volume 0 P := by
  rw [idealGasIsotherm_residualIntegrand_eq_zero]
  exact intervalIntegrable_const

/-- The witness's standard chemical potential at `P° = 1` is zero. -/
theorem idealGasIsotherm_standardChemicalPotential :
    idealGasIsotherm.standardChemicalPotential 1 = 0 := by
  change Real.log 1 - (1 : ℝ) * 1 * Real.log (1 / 1) = 0
  simp

/-- The derived chemical-potential/activity relation specializes to the witness
with zero standard chemical potential. -/
theorem idealGasIsotherm_mu_activity {P : ℝ} (hP : 0 < P) :
    idealGasIsotherm.mu P =
      0 + idealGasIsotherm.R * idealGasIsotherm.T *
        Real.log (idealGasIsotherm.activity 1 P) := by
  rw [← idealGasIsotherm_standardChemicalPotential]
  exact chemicalPotential_eq_standard_add_log_activity idealGasIsotherm (by norm_num) hP

/-- The witness realizes the ideal-gas coefficient conclusion by applying the
proved general theorem, rather than by unfolding the target equality. -/
theorem idealGasIsotherm_phi_eq_one {P : ℝ} (hP : 0 < P) :
    idealGasIsotherm.phi P = 1 := by
  exact idealGas_fugacityCoefficient_eq_one idealGasIsotherm hP
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (idealGasIsotherm_intervalIntegrable hP)

/-- The complete ideal-gas theorem applies to the concrete witness. -/
theorem idealGasIsotherm_ideal_bundle :
    (∀ {P : ℝ}, 0 < P → idealGasIsotherm.phi P = 1) ∧
    (∀ {P : ℝ}, 0 < P → idealGasIsotherm.activity 1 P = P / 1) ∧
    (∃ P : ℝ, 0 < P ∧ idealGasIsotherm.activity 1 P ≠ 1) := by
  exact ideal_gas_fugacity_activity idealGasIsotherm (by norm_num)
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (fun hp => idealGasIsotherm_intervalIntegrable hp)

/-- The main real-gas theorem applies to the witness and yields the nontrivial
derivative value $1/2$ for $\log f$ at $P=2$. -/
theorem idealGasIsotherm_main_log_derivative :
    HasDerivAt (fun p : ℝ => Real.log (idealGasIsotherm.fugacity p)) (1 / 2) 2 := by
  have hmain := fugacity_coefficient_activity idealGasIsotherm
    (Pstd := 1) (P := 2) (by norm_num) (by norm_num)
    (idealGasIsotherm_intervalIntegrable (by norm_num))
  have hderiv := hmain.1
  change HasDerivAt (fun p : ℝ => Real.log p) ((1 / 2) / (1 * 1)) 2 at hderiv
  norm_num at hderiv
  exact hderiv

/-- At twice the unit reference pressure, the witness has activity $2\ne1$. -/
theorem idealGasIsotherm_activity_two_ne_one :
    idealGasIsotherm.activity 1 2 ≠ 1 := by
  rw [idealGas_activity_eq idealGasIsotherm (by norm_num)
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (idealGasIsotherm_intervalIntegrable (by norm_num))]
  norm_num

/-- A packaged nonemptiness and nonconstancy check: the ideal-gas isotherm is a
concrete inhabitant, its coefficient at `P = 2` is one, and its activity there
is two rather than one. -/
theorem idealGasIsotherm_nontriviality :
    idealGasIsotherm.phi 2 = 1 ∧
    idealGasIsotherm.activity 1 2 = 2 ∧
    idealGasIsotherm.activity 1 2 ≠ 1 := by
  refine ⟨idealGasIsotherm_phi_eq_one (by norm_num), ?_,
    idealGasIsotherm_activity_two_ne_one⟩
  rw [idealGas_activity_eq idealGasIsotherm (by norm_num)
    (fun hp => idealGasIsotherm_Z_eq_one hp)
    (idealGasIsotherm_intervalIntegrable (by norm_num))]
  norm_num

end

end ACT
