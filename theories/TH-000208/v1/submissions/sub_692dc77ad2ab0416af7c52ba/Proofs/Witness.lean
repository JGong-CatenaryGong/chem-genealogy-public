import Statements
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

noncomputable section

namespace CONVEXPHASE

/-- First concrete candidate phase: `g₀(x) = x²`. -/
def witnessAlpha : PhaseCurve where
  g := fun x => x ^ 2
  differentiableOn := (differentiable_pow 2).differentiableOn

/-- Second concrete candidate phase: `g₁(x) = (x-1)²`. -/
def witnessBeta : PhaseCurve where
  g := fun x => (x - 1) ^ 2
  differentiableOn := ((differentiable_id.sub_const 1).pow 2).differentiableOn

/-- Two candidate phases indexed by `Bool`. -/
def witnessPhases : Bool → PhaseCurve
  | false => witnessAlpha
  | true => witnessBeta

/-- Concrete zero lower convex envelope for the two parabolas. -/
def witnessEnvelope : ℝ → ℝ := fun _ => 0

/-- The zero function is convex on the composition interval. -/
theorem witnessEnvelope_convex :
    ConvexOn ℝ compositionDomain witnessEnvelope := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy u v hu hv huv
  simp [witnessEnvelope]

/-- Non-vacuity of the envelope interface: zero is the greatest convex lower
    bound of `x²` and `(x-1)²` on [0,1]. Maximality follows by applying
    convexity between the endpoints zero and one. -/
theorem witness_isLowerConvexEnvelope :
    IsLowerConvexEnvelope witnessPhases witnessEnvelope := by
  refine ⟨witnessEnvelope_convex, ?_, ?_⟩
  · intro i x hx
    cases i
    · simpa only [witnessPhases, witnessAlpha, witnessEnvelope] using sq_nonneg x
    · simpa only [witnessPhases, witnessBeta, witnessEnvelope] using sq_nonneg (x - 1)
  · intro F hF hbelow x hx
    have h0 := hbelow false 0 (by simp [compositionDomain])
    have h1 := hbelow true 1 (by simp [compositionDomain])
    have h0' : F 0 ≤ 0 := by
      simpa [witnessPhases, witnessAlpha] using h0
    have h1' : F 1 ≤ 0 := by
      simpa [witnessPhases, witnessBeta] using h1
    have hconv := hF.2 (show (0 : ℝ) ∈ compositionDomain by simp [compositionDomain])
      (show (1 : ℝ) ∈ compositionDomain by simp [compositionDomain])
      (sub_nonneg.mpr hx.2) hx.1 (by ring : (1 - x) + x = 1)
    have hw0 := mul_le_mul_of_nonneg_left h0' (sub_nonneg.mpr hx.2)
    have hw1 := mul_le_mul_of_nonneg_left h1' hx.1
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
    change F x ≤ 0
    linarith

/-- A complete fixed-`T`, fixed-`p` bulk-equilibrium witness with zero
    interfacial-energy contribution. -/
def witnessBulkModel : BulkPhaseModel Bool where
  T := 298.15
  p := 100000
  phases := witnessPhases
  equilibriumEnergy := witnessEnvelope
  envelope := witness_isLowerConvexEnvelope
  interfacialEnergy := 0
  interfacialEnergy_zero := rfl

/-- The zero line is a global supporting common tangent at `x=0` and `x=1`. -/
theorem witnessCommonTangent :
    CommonTangent witnessPhases false true 0 1 0 0 where
  xα_mem := by simp [compositionDomain]
  xβ_mem := by simp [compositionDomain]
  slope_α := by
    simpa [witnessPhases, witnessAlpha] using
      ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
  slope_β := by
    simpa [witnessPhases, witnessBeta] using
      (((hasDerivAt_id' (1 : ℝ)).sub_const 1).fun_pow 2)
  value_α := by norm_num [witnessPhases, witnessAlpha, tangentLine]
  value_β := by norm_num [witnessPhases, witnessBeta, tangentLine]
  support := by
    intro i x hx
    cases i
    · simpa [witnessPhases, witnessAlpha, tangentLine] using sq_nonneg x
    · simpa [witnessPhases, witnessBeta, tangentLine] using sq_nonneg (x - 1)

/-- At overall composition `1/4`, mixing the endpoints with phase fractions
    `3/4` and `1/4` gives zero energy, strictly below either pure phase. -/
theorem witness_mixture_strictly_below_pure_phases :
    mixtureEnergy (witnessPhases false).g (witnessPhases true).g 0 1 (1 / 4) = 0 ∧
    0 < (witnessPhases false).g (1 / 4) ∧
    0 < (witnessPhases true).g (1 / 4) ∧
    betaFraction 0 (1 / 4) 1 = 1 / 4 := by
  norm_num [mixtureEnergy, witnessPhases, witnessAlpha, witnessBeta, betaFraction]

/-- Concrete instantiation of the primary theorem: the model and tangent are
    nonempty, the lever fraction is `1/4`, the equilibrium energy is zero, and
    the two A chemical potentials coincide. -/
theorem witness_main_quarter :
    betaFraction 0 (1 / 4) 1 = 1 / 4 ∧
    witnessBulkModel.equilibriumEnergy (1 / 4) = 0 ∧
    chemicalPotentialA (witnessBulkModel.phases false) 0 =
      chemicalPotentialA (witnessBulkModel.phases true) 1 ∧
    0 < betaFraction 0 (1 / 4) 1 := by
  have hmain := convexphase_main witnessBulkModel false true
    (xα := 0) (xβ := 1) (m := 0) (b := 0) (x := 1 / 4)
    witnessCommonTangent (by norm_num) (by norm_num)
  rcases hmain with ⟨hslope, hsecant, hmuA, hmuB, hpos, hlt,
    halpha, hcomp, hE, hmix⟩
  refine ⟨?_, ?_, hmuA, hpos⟩
  · norm_num [betaFraction]
  · calc
      witnessBulkModel.equilibriumEnergy (1 / 4) = tangentLine 0 0 (1 / 4) := hE
      _ = 0 := by norm_num [tangentLine]

end CONVEXPHASE
