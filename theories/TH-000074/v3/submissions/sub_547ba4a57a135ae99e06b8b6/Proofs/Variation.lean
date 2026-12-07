import Definitions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

open MeasureTheory Filter
open scoped Topology

namespace LDAX

theorem dirac_deriv (s : ℝ) : HasDerivAt dirac (potential s) s := by
  have hp := (Real.hasDerivAt_rpow_const (x := s) (p := (4/3 : ℝ)) (Or.inr (by norm_num))).const_mul
    (-(3/4 : ℝ) * (3/Real.pi)^(1/3 : ℝ))
  unfold dirac potential
  convert hp using 1
  rw [show (4/3 : ℝ) - 1 = 1/3 by norm_num]
  ring

theorem xcDensity_deriv {ε ε' : ℝ → ℝ} {s : ℝ} (hε : HasDerivAt ε (ε' s) s) :
    HasDerivAt (xcDensity ε) (ε s + s * ε' s) s := by
  unfold xcDensity
  simpa only [Pi.mul_def, id_eq, one_mul] using! (hasDerivAt_id s).mul hε

theorem dirac_deriv_one_neg : deriv dirac 1 < 0 := by
  rw [(dirac_deriv 1).deriv]
  simp only [potential, Real.one_rpow, mul_one, neg_lt_zero]
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _

theorem localEnergy_variation {f v : ℝ → ℝ}
    {ρ η : Space → ℝ} {U : Set ℝ} {B : Space → ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ))
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x => f (ρ x + t * η x)) volume)
    (hi : Integrable (fun x => f (ρ x)) volume)
    (hv : AEStronglyMeasurable (fun x => v (ρ x) * η x) volume)
    (hL : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (B x))
      (fun t => f (ρ x + t * η x)) U)
    (hB : Integrable B volume)
    (hd : ∀ᵐ x ∂volume, HasDerivAt f (v (ρ x)) (ρ x)) :
    HasDerivAt (fun t => localEnergy f (fun x => ρ x + t * η x))
      (∫ x, v (ρ x) * η x) 0 := by
  have hdiff : ∀ᵐ x ∂volume, HasDerivAt (fun t : ℝ => f (ρ x + t * η x))
      (v (ρ x) * η x) 0 := by
    filter_upwards [hd] with x hx
    have hpath : HasDerivAt (fun t : ℝ => ρ x + t * η x) (η x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η x)).const_add (ρ x)
    have hx' : HasDerivAt f (v (ρ x)) (ρ x + 0 * η x) := by simpa using hx
    exact hx'.comp (h := fun t : ℝ => ρ x + t * η x) 0 hpath
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun t x => f (ρ x + t * η x)) hU hm (by simpa using hi) hv hL hB hdiff).2

theorem dirac_variation
    {ρ η : Space → ℝ} {U : Set ℝ} {B : Space → ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ))
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x => dirac (ρ x + t * η x)) volume)
    (hi : Integrable (fun x => dirac (ρ x)) volume)
    (hv : AEStronglyMeasurable (fun x => potential (ρ x) * η x) volume)
    (hL : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (B x))
      (fun t => dirac (ρ x + t * η x)) U)
    (hB : Integrable B volume) :
    HasDerivAt (fun t => localEnergy dirac (fun x => ρ x + t * η x))
      (∫ x, potential (ρ x) * η x) 0 :=
  localEnergy_variation hU hm hi hv hL hB (Filter.Eventually.of_forall fun x => dirac_deriv (ρ x))

theorem xc_variation {ε ε' : ℝ → ℝ}
    {ρ η : Space → ℝ} {U : Set ℝ} {B : Space → ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ))
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x => xcDensity ε (ρ x + t * η x)) volume)
    (hi : Integrable (fun x => xcDensity ε (ρ x)) volume)
    (hv : AEStronglyMeasurable (fun x => (ε (ρ x) + (ρ x) * ε' (ρ x)) * η x) volume)
    (hL : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (B x))
      (fun t => xcDensity ε (ρ x + t * η x)) U)
    (hB : Integrable B volume)
    (hε : ∀ᵐ x ∂volume, HasDerivAt ε (ε' (ρ x)) (ρ x)) :
    HasDerivAt (fun t => localEnergy (xcDensity ε) (fun x => ρ x + t * η x))
      (∫ x, (ε (ρ x) + (ρ x) * ε' (ρ x)) * η x) 0 :=
  localEnergy_variation (v := fun s => ε s + s * ε' s) hU hm hi hv hL hB
    (hε.mono fun _ hx => xcDensity_deriv hx)

end LDAX

