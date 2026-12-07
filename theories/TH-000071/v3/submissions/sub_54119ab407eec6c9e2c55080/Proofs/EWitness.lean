import Statements
import Proofs.EDensity
import Proofs.EForce

noncomputable section
open MeasureTheory Metric Set
namespace EDEN

theorem normalized_spatial_witness :
    ∃ ψ : Point × Unit → ℂ,
      Integrable (fun z => ‖ψ z‖ ^ 2) (volume.prod (Measure.dirac ())) ∧
      (∫ z, ‖ψ z‖ ^ 2 ∂volume.prod (Measure.dirac ())) = 1 := by
  classical
  let B := ball (0 : Point) 1
  let m := volume.real B
  have hB : MeasurableSet B := measurableSet_ball
  have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' hfin
  let ψ : Point × Unit → ℂ := fun z =>
    B.indicator (fun _ => (Real.sqrt m⁻¹ : ℂ)) z.1
  let f : Point → ℝ := B.indicator (fun _ => m⁻¹)
  have hsq (z : Point × Unit) : ‖ψ z‖ ^ 2 = f z.1 := by
    by_cases hz : z.1 ∈ B
    · simp [ψ, f, hz, Real.sq_sqrt hpos.le]
    · simp [ψ, f, hz]
  refine ⟨ψ, ?_, ?_⟩
  · simp_rw [hsq]
    exact ((integrableOn_const hfin).integrable_indicator hB).comp_fst _
  · simp_rw [hsq]
    rw [integral_fun_fst, show (∫ x, f x) = 1 by
      rw [show f = B.indicator (fun _ => m⁻¹) by rfl, integral_indicator hB,
        setIntegral_const, smul_eq_mul]
      exact mul_inv_cancel₀ hpos.ne']
    simp

theorem density_force_witness :
    ∃ ψ : Point × Unit → ℂ,
      (∫ z, ‖ψ z‖ ^ 2 ∂volume.prod (Measure.dirac ())) = 1 ∧
      (∫ r, electronDensity 1 (Measure.dirac ()) ψ r) = 1 ∧
      (deriv (fun t : ℝ => 0 + nuclearEnergyPath (fun _ : Fin 1 => 1)
        (fun _ => 0) 0 0 t) 0 = 0 ↔
        electronicGradient (electronDensity 1 (Measure.dirac ()) ψ) 1 0 0 =
          nuclearRepulsion (fun _ : Fin 1 => 1) (fun _ => 0) 0 0) := by
  obtain ⟨ψ, hL1, hu⟩ := normalized_spatial_witness
  have h := density_force_balance 1 (Measure.dirac ()) ψ hL1 hu
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (0 : Point)) 0 0
    (fun _ : ℝ × ℝ => (0 : ℝ)) (fun _ => (0 : ℝ)) 0 0
    (hasFDerivAt_const _ _) (hasDerivAt_const _ _) (by simp)
    (fun b hb => (hb (Subsingleton.elim _ _)).elim)
    (by simp [coulombDirection])
    (by simpa [electronicGradient, coulombDirection] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact ⟨ψ, hu, by simpa using h.1, h.2.2.1⟩

end EDEN

