import Statements

/-!
# ChemRelation — proofs

The Stern–Volmer side reuses `SternVolmer.sternVolmer_ratio_eq_response`.
The Fano side uses `FANO.profile_at_inv`, `FANO.profile_le_max`, and the
elementary ring rewrites relating `D²(1+q²)` to the kernel
`AffineResponse.response` at `x=q²`.
-/

noncomputable section

namespace ChemRelation

open ChemLean.Kernel SternVolmer FANO

/-- Stern–Volmer ratio is the left endpoint's kernel affine response. -/
theorem sternVolmerAffine : sternVolmerAffineStatement := by
  intro k0 kq q hk0
  exact SternVolmer.sternVolmer_ratio_eq_response k0 kq q hk0

/-- Fano peak is affine in `q²` with slope and intercept `D²`. -/
theorem fanoPeakAffine : fanoPeakAffineStatement := by
  intro D q hq
  rw [FANO.profile_at_inv D q hq]
  unfold fanoPeakResponse AffineResponse.response
  ring

/-- The Fano peak response bounds the full profile from above for `D ≥ 0`. -/
theorem fanoPeakUpper : fanoPeakUpperStatement := by
  intro D q ε hD
  have h := FANO.profile_le_max D q ε hD
  unfold fanoPeakResponse AffineResponse.response
  convert h using 1
  ring

/-- Coefficient-shape comparison between the two affine families. -/
theorem coefficientShape : coefficientShapeStatement := by
  constructor
  · intro D
    rfl
  · intro k0 kq
    rfl

/-- The two-parameter Stern–Volmer family is not contained in the one-parameter
Fano-peak family of responses with equal slope and intercept. -/
theorem noFullParameterIdentification : noFullParameterIdentificationStatement := by
  refine ⟨1, 2, by norm_num, ?_, ?_⟩
  · unfold SternVolmer.sternVolmerResponse SternVolmer.sternVolmerConstant
    norm_num
  · intro D
    rfl

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨sternVolmerAffine, fanoPeakAffine, fanoPeakUpper, coefficientShape,
    noFullParameterIdentification⟩

/-- Concrete witness: `k0=1, kq=1, D=1, q=1` gives the common affine shape
`x ↦ x + 1` and value `2` on both sides. -/
theorem witness : witnessStatement := by
  have hsv : SternVolmer.sternVolmerRatio 1 1 1 = 2 := by
    norm_num [SternVolmer.sternVolmerRatio, SternVolmer.totalDecayRate]
  have hfano : FANO.profile 1 1 1 = 2 := by
    unfold FANO.profile
    norm_num
  have hsvSlope : (SternVolmer.sternVolmerResponse 1 1).slope = 1 := by
    unfold SternVolmer.sternVolmerResponse SternVolmer.sternVolmerConstant
    norm_num
  have hfanoSlope : (fanoPeakResponse 1).slope = 1 := by
    unfold fanoPeakResponse
    norm_num
  have hresp : (SternVolmer.sternVolmerResponse 1 1).response 1 =
      (fanoPeakResponse 1).response (1 ^ 2) := by
    unfold SternVolmer.sternVolmerResponse SternVolmer.sternVolmerConstant
      fanoPeakResponse AffineResponse.response
    norm_num
  exact ⟨hsv, hfano, hsvSlope, hfanoSlope, hresp⟩

end ChemRelation
