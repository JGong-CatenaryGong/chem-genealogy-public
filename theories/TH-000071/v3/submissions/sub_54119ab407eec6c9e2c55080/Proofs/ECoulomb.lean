import Proofs.EForce
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace EDEN

def attractionIntegrand (ρ : Point → ℝ) (Z : ℝ) (R v : Point) (t : ℝ) (r : Point) : ℝ :=
  -(Z * ρ r) / ‖(R - r) + t • v‖

theorem fixedDensity_hasDerivAt (ρ : Point → ℝ) (Z : ℝ) (R v : Point) (hρ : Measurable ρ)
    (s : Set ℝ) (hs : s ∈ 𝓝 0) (bound : Point → ℝ)
    (henergy : Integrable (attractionIntegrand ρ Z R v 0))
    (hlip : ∀ᵐ r, LipschitzOnWith (Real.nnabs (bound r))
      (fun t => attractionIntegrand ρ Z R v t r) s) (hbound : Integrable bound) :
    HasDerivAt (fun t => ∫ r, attractionIntegrand ρ Z R v t r)
      (electronicGradient ρ Z R v) 0 := by
  have hm (t : ℝ) : AEStronglyMeasurable (attractionIntegrand ρ Z R v t) volume := by
    apply Measurable.aestronglyMeasurable
    unfold attractionIntegrand
    fun_prop
  have hd : AEStronglyMeasurable (fun r => Z * ρ r * coulombDirection (R - r) v) volume := by
    apply Measurable.aestronglyMeasurable
    unfold coulombDirection
    fun_prop
  have hp : ∀ᵐ r, HasDerivAt (fun t => attractionIntegrand ρ Z R v t r)
      (Z * ρ r * coulombDirection (R - r) v) 0 := by
    filter_upwards [volume.ae_ne R] with r hr
    simpa [attractionIntegrand] using
      pairEnergy_hasDerivAt (R - r) v (-(Z * ρ r)) (sub_ne_zero.mpr hr.symm)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip hs
    (Eventually.of_forall hm) henergy hd hlip hbound hp).2
  simpa only [electronicGradient, mul_assoc, integral_const_mul] using h

end EDEN
