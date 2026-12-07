import Proofs.Variation
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory

namespace LDAX

private theorem cube_integral (g : ℝ → ℝ) (hg : g 0 = 0) (s : ℝ) :
    (∫ x : Space, g ((Set.Icc (0 : Space) 1).indicator (fun _ => s) x)) = g s := by
  classical
  let Q := Set.Icc (0 : Space) (1 : Space)
  have hfun (x : Space) : g (Q.indicator (fun _ => s) x) = Q.indicator (fun _ => g s) x := by
    by_cases hx : x ∈ Q <;> simp [hx, hg]
  change (∫ x : Space, g (Q.indicator (fun _ => s) x)) = g s
  simp_rw [hfun]
  rw [integral_indicator_const _ measurableSet_Icc]
  simp [measureReal_def, Real.volume_Icc_pi]

theorem finite_variation_witness :
    ∃ ρ : Space → ℝ, (∀ x, 0 ≤ ρ x) ∧
      (∫ x, potential (ρ x) * ρ x) < 0 ∧
      HasDerivAt (fun t => localEnergy dirac (fun x => ρ x + t * ρ x))
        (∫ x, potential (ρ x) * ρ x) 0 := by
  classical
  let Q := Set.Icc (0 : Space) (1 : Space)
  let ρ := Q.indicator (fun _ => (1 : ℝ))
  have hval : (∫ x, potential (ρ x) * ρ x) = potential 1 := by
    simpa [ρ, Q] using cube_integral (fun s => potential s * s) (by simp) 1
  have hpath (t : ℝ) : localEnergy dirac (fun x => ρ x + t * ρ x) = dirac (1 + t) := by
    have heq (x : Space) : ρ x + t * ρ x = Q.indicator (fun _ => 1 + t) x := by
      by_cases hx : x ∈ Q <;> simp [ρ, hx]
    unfold localEnergy
    simp_rw [heq]
    exact cube_integral dirac (by simp [dirac, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]) _
  refine ⟨ρ, fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Q <;> simp [ρ, hx]
  · rw [hval, ← (dirac_deriv 1).deriv]
    exact dirac_deriv_one_neg
  · simp_rw [hpath]
    rw [hval]
    have hd : HasDerivAt dirac (potential 1) (1 + (0 : ℝ)) := by simpa using dirac_deriv 1
    simpa only [Function.comp_def, id_eq, mul_one] using!
      hd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add 1)

end LDAX
