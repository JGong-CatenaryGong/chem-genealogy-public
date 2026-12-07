import Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LDAX

open MeasureTheory

theorem spin_half_density (s : ℝ) (hs : 0 ≤ s) :
    spinDensity (s / 2) (s / 2) = dirac s := by
  have hc : (6 / Real.pi : ℝ) = 2 * (3 / Real.pi) := by ring
  have he : (4/3 : ℝ) = 1/3 + 1 := by norm_num
  have hp : (0 : ℝ) < 2 ^ (1/3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  unfold spinDensity dirac
  rw [hc, Real.mul_rpow (by norm_num) (div_nonneg (by norm_num) Real.pi_pos.le),
    Real.div_rpow hs (by norm_num), show (2 : ℝ) ^ (4/3 : ℝ) = 2 ^ (1/3 : ℝ) * 2 by
      rw [he, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]]
  field_simp [hp.ne']
  ring

theorem spin_reduction (ρ : Space → ℝ) (hρ : ∀ x, 0 ≤ ρ x) :
    spinEnergy (fun x => ρ x / 2) (fun x => ρ x / 2) = localEnergy dirac ρ := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => spin_half_density (ρ x) (hρ x))

theorem finite_exchange_witness :
    ∃ ρ : Space → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable (fun x => dirac (ρ x)) ∧
      localEnergy dirac ρ < 0 ∧
      spinEnergy (fun x => ρ x / 2) (fun x => ρ x / 2) = localEnergy dirac ρ := by
  classical
  let Q := Set.Icc (0 : Space) (1 : Space)
  have hQ : MeasurableSet Q := measurableSet_Icc
  have hvol : volume Q = 1 := by simp [Q, Real.volume_Icc_pi]
  let ρ : Space → ℝ := Q.indicator (fun _ => 1)
  have hρ (x : Space) : 0 ≤ ρ x := by
    by_cases hx : x ∈ Q <;> simp [ρ, hx]
  have hfun : (fun x => dirac (ρ x)) = Q.indicator (fun _ => dirac 1) := by
    funext x
    by_cases hx : x ∈ Q
    · simp [ρ, hx]
    · simp [ρ, hx, dirac, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  refine ⟨ρ, hρ, ?_, ?_, spin_reduction ρ hρ⟩
  · rw [hfun]
    exact (integrableOn_const (by simp [hvol] : volume Q ≠ ⊤)).integrable_indicator hQ
  · unfold localEnergy
    rw [show (∫ x, dirac (ρ x)) = ∫ x, Q.indicator (fun _ => dirac 1) x from
      congrArg (fun f : Space → ℝ => ∫ x, f x) hfun, integral_indicator_const _ hQ]
    simp only [measureReal_def, hvol, ENNReal.toReal_one, one_smul, dirac, Real.one_rpow, mul_one]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _)

end LDAX
