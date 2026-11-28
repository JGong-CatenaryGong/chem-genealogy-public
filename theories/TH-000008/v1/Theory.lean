import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
  M0 statement skeleton for the Landau-Zener linear-sweep model, version
  `lz-linear-sweep-v1`.

  Scope and conventions (M0 decisions D2 and D15 and
  `docs/M0-CONSISTENCY.md` section 6.4): two diabatic states with a linear
  crossing `Delta(t) = alpha * t`, constant real coupling `V`, a prescribed
  classical nuclear trajectory, and a single isolated passage. The diabatic
  survival probability is
  `P_dia = exp(-2 pi V^2 / (hbar |alpha|))`, the adiabatic survival
  (adiabatic passage) probability is `P_ad = 1 - P_dia` (adiabatic survival, not a transition between adiabats), and `Delta_cross = 2 |V|`. Coupling and
  crossing gap are not independent parameters; a probability is not a rate
  without an attempt/path model. `P_dia` is the exact probability of the ideal
  isolated linear infinite-time two-state model; finite windows, multiple
  passages, dephasing, and semiclassical trajectories are separate limitations
  (D15). The declared two-observable channel `(Delta_cross, P_dia)` is
  sufficient for `(|V|, alpha)` on its stated branch; `P_dia` alone is
  insufficient. No global minimality over all conceivable channels is claimed.

  The numeric carrier is `Real`. No chemical claim is made by the definitions
  below; the card in `audit/theory-cards/LZ.json` is authoritative.
-/

noncomputable section

namespace CompChemGenealogy.Theories.LZ

/-- Parameters of the two-state linear-sweep model. `slope` is
`alpha = d Delta / d t`; `hbar` is in eV times the same time unit. The fields
`hbar_pos` and `slope_ne_zero` are premises, not derived facts. -/
structure LZParameters where
  /-- Constant real diabatic coupling `V`. -/
  coupling : ℝ
  /-- Signed diabatic slope difference `alpha`. -/
  slope : ℝ
  /-- Reduced Planck constant in the declared energy-time units. -/
  hbar : ℝ
  /-- Positivity of `hbar`. -/
  hbar_pos : 0 < hbar
  /-- The slope is nonzero, so the adiabaticity denominator is guarded. -/
  slope_ne_zero : slope ≠ 0

/-- Which branch probability a channel reports. -/
inductive LZProbabilityType where
  /-- Probability of staying on the diabatic state (nonadiabatic transition). -/
  | diabaticSurvival
  /-- Probability of remaining on the same adiabat (adiabatic survival, also
  called adiabatic passage). This is not a transition between adiabats. -/
  | adiabaticSurvival

/-- Crossing gap `Delta_cross = 2 |V|` at the diabatic crossing. -/
def crossingGap (P : LZParameters) : ℝ :=
  2 * |P.coupling|

/-- Dimensionless adiabaticity parameter `xi = 2 pi V^2 / (hbar |alpha|)`. -/
def adiabaticity (P : LZParameters) : ℝ :=
  2 * Real.pi * P.coupling ^ 2 / (P.hbar * |P.slope|)

/-- The exponent `-xi` of the Landau-Zener probability. -/
def exponent (P : LZParameters) : ℝ :=
  - adiabaticity P

/-- Branch probability selected by the declared probability type. -/
def probability (kind : LZProbabilityType) (P : LZParameters) : ℝ :=
  match kind with
  | .diabaticSurvival => Real.exp (- adiabaticity P)
  | .adiabaticSurvival => 1 - Real.exp (- adiabaticity P)

/-- The diabatic survival probability is strictly positive. -/
theorem diabaticProbability_pos (P : LZParameters) :
    0 < probability .diabaticSurvival P :=
  Real.exp_pos _

/-- The diabatic branch is the exponential of the negative adiabaticity. -/
theorem diabaticSurvival_eq_exp (P : LZParameters) :
    probability .diabaticSurvival P = Real.exp (- adiabaticity P) :=
  rfl

/-- The adiabatic-survival branch is one minus the diabatic-survival branch.
This is the naming convention: `adiabaticSurvival` is adiabatic passage, not a
transition between adiabatic states. -/
theorem adiabaticSurvival_eq_one_sub_diabatic (P : LZParameters) :
    probability .adiabaticSurvival P =
      1 - probability .diabaticSurvival P :=
  rfl

/-- The adiabaticity parameter is positive whenever the coupling is nonzero. -/
theorem adiabaticity_pos (P : LZParameters) (hV : P.coupling ≠ 0) :
    0 < adiabaticity P := by
  unfold adiabaticity
  have hnum : 0 < 2 * Real.pi * P.coupling ^ 2 := by
    have h2pi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    exact mul_pos h2pi (sq_pos_of_ne_zero hV)
  have hden : 0 < P.hbar * |P.slope| :=
    mul_pos P.hbar_pos (abs_pos.mpr P.slope_ne_zero)
  exact div_pos hnum hden

/-- With nonzero coupling the diabatic survival probability is strictly below
one. -/
theorem diabaticProbability_lt_one (P : LZParameters) (hV : P.coupling ≠ 0) :
    probability .diabaticSurvival P < 1 := by
  rw [diabaticSurvival_eq_exp, Real.exp_lt_one_iff]
  have hxi : 0 < adiabaticity P := adiabaticity_pos P hV
  linarith

/-- With nonzero coupling the adiabatic-survival probability is strictly
positive. -/
theorem adiabaticProbability_pos (P : LZParameters) (hV : P.coupling ≠ 0) :
    0 < probability .adiabaticSurvival P := by
  rw [adiabaticSurvival_eq_one_sub_diabatic]
  have h := diabaticProbability_lt_one P hV
  linarith

/-- The same exponent written with the crossing gap:
`-pi Delta_cross^2 / (2 hbar |alpha|)`. This is an equivalent form, not an
independent parameter. -/
def exponentViaCrossingGap (gap hbar slope : ℝ) : ℝ :=
  - Real.pi * gap ^ 2 / (2 * hbar * |slope|)

/-- Conversion of a per-crossing probability to a rate requires a declared
crossing frequency `nu_cross` (crossings per unit time). -/
def rateFromCrossingFrequency
    (kind : LZProbabilityType) (P : LZParameters) (nuCross : ℝ) : ℝ :=
  probability kind P * nuCross

/-- Coupling inferred from the crossing gap: `V = Delta_cross / 2`. -/
def couplingFromCrossingGap (gap : ℝ) : ℝ :=
  gap / 2

/-- Inputs of the two-observable decoder. The fields are the declared bounds:
a strictly positive crossing gap, `0 < P < 1`, and a positive `hbar`. The
strict positivity is the positive-`V` branch of the crossing-gap observation. -/
structure LZDecoderInput where
  /-- The observed crossing gap `Delta_cross`. -/
  crossingGap : ℝ
  /-- The observed diabatic survival probability. -/
  probability : ℝ
  /-- The declared `hbar`. -/
  hbar : ℝ
  /-- The crossing gap is strictly positive. -/
  gap_pos : 0 < crossingGap
  /-- The probability is strictly positive. -/
  probability_pos : 0 < probability
  /-- The probability is strictly below one. -/
  probability_lt_one : probability < 1
  /-- The declared `hbar` is positive. -/
  hbar_pos : 0 < hbar

/-- The crossing gap is nonzero on the declared decoder domain. -/
theorem LZDecoderInput.gap_ne_zero (D : LZDecoderInput) : D.crossingGap ≠ 0 :=
  ne_of_gt D.gap_pos

/-- Decoded coupling `V = Delta_cross / 2` on the positive branch. -/
def decodedCoupling (D : LZDecoderInput) : ℝ :=
  D.crossingGap / 2

/-- Decoding the crossing gap recovers a positive coupling. -/
theorem decodedCoupling_pos (D : LZDecoderInput) : 0 < decodedCoupling D :=
  div_pos D.gap_pos (by norm_num)

/-- The decoded coupling reproduces the observed crossing gap. -/
theorem two_mul_decodedCoupling (D : LZDecoderInput) :
    2 * decodedCoupling D = D.crossingGap := by
  unfold decodedCoupling
  ring

/-- Decoded slope `alpha = pi Delta_cross^2 / (2 hbar (-ln P_dia))` on the
positive branch. This is the declared two-observable channel, not a claim of
global minimality over all conceivable channels. -/
def decodedSlope (D : LZDecoderInput) : ℝ :=
  Real.pi * D.crossingGap ^ 2 / (2 * D.hbar * (- Real.log D.probability))

/-- Decoder bound: the decoded slope is strictly positive on the declared
domain. -/
theorem decodedSlope_pos (D : LZDecoderInput) : 0 < decodedSlope D := by
  unfold decodedSlope
  have hlog : 0 < - Real.log D.probability := by
    have := Real.log_neg D.probability_pos D.probability_lt_one
    linarith
  have hgap2 : 0 < D.crossingGap ^ 2 := sq_pos_of_ne_zero D.gap_ne_zero
  have hnum : 0 < Real.pi * D.crossingGap ^ 2 := mul_pos Real.pi_pos hgap2
  have htwo : 0 < 2 * D.hbar := mul_pos (by norm_num : (0 : ℝ) < 2) D.hbar_pos
  have hden : 0 < 2 * D.hbar * (- Real.log D.probability) := mul_pos htwo hlog
  exact div_pos hnum hden

/-- The decoder input generated by a model on the declared positive branch
`V > 0`, `alpha > 0`. It feeds the original model-generated
`(Delta_cross, P_dia)` into the decoder. -/
def decoderInputOfModel (P : LZParameters) (hV : 0 < P.coupling) (_hAlpha : 0 < P.slope) :
    LZDecoderInput where
  crossingGap := crossingGap P
  probability := probability .diabaticSurvival P
  hbar := P.hbar
  gap_pos := by
    unfold crossingGap
    rw [abs_of_pos hV]
    exact mul_pos (by norm_num) hV
  probability_pos := diabaticProbability_pos P
  probability_lt_one := diabaticProbability_lt_one P (ne_of_gt hV)
  hbar_pos := P.hbar_pos

/-- The generated decoder input carries exactly the model crossing gap and the
model diabatic survival probability. -/
theorem decoderInputOfModel_observations (P : LZParameters)
    (hV : 0 < P.coupling) (hAlpha : 0 < P.slope) :
    (decoderInputOfModel P hV hAlpha).crossingGap = crossingGap P ∧
    (decoderInputOfModel P hV hAlpha).probability =
      probability .diabaticSurvival P :=
  ⟨rfl, rfl⟩

/-- Decoder correctness for the coupling: the decoded `V` is the original
model coupling on the positive branch. -/
theorem decodedCoupling_of_model (P : LZParameters)
    (hV : 0 < P.coupling) (hAlpha : 0 < P.slope) :
    decodedCoupling (decoderInputOfModel P hV hAlpha) = P.coupling := by
  have hgap := (decoderInputOfModel_observations P hV hAlpha).1
  unfold decodedCoupling
  rw [hgap]
  unfold crossingGap
  rw [abs_of_pos hV]
  ring

/-- Decoder correctness for the slope: the decoded `alpha` is the original
model slope on the positive branch. -/
theorem decodedSlope_of_model (P : LZParameters)
    (hV : 0 < P.coupling) (hAlpha : 0 < P.slope) :
    decodedSlope (decoderInputOfModel P hV hAlpha) = P.slope := by
  have hgap := (decoderInputOfModel_observations P hV hAlpha).1
  have hprob := (decoderInputOfModel_observations P hV hAlpha).2
  have hhbar : (decoderInputOfModel P hV hAlpha).hbar = P.hbar := rfl
  have hlog : - Real.log (probability .diabaticSurvival P) = adiabaticity P := by
    rw [diabaticSurvival_eq_exp, Real.log_exp]
    ring
  unfold decodedSlope
  rw [hgap, hprob, hhbar, hlog]
  unfold adiabaticity crossingGap
  rw [abs_of_pos hV, abs_of_pos hAlpha]
  field_simp [ne_of_gt P.hbar_pos, ne_of_gt hAlpha]
  ring

/-- Combined decoder correctness on the positive branch: both decoded
parameters are the original model parameters, and the decoder input is the
model-generated `(Delta_cross, P_dia)` observation. -/
theorem decoder_recovers_model (P : LZParameters)
    (hV : 0 < P.coupling) (hAlpha : 0 < P.slope) :
    decodedCoupling (decoderInputOfModel P hV hAlpha) = P.coupling ∧
    decodedSlope (decoderInputOfModel P hV hAlpha) = P.slope ∧
    (decoderInputOfModel P hV hAlpha).crossingGap = crossingGap P ∧
    (decoderInputOfModel P hV hAlpha).probability =
      probability .diabaticSurvival P :=
  ⟨decodedCoupling_of_model P hV hAlpha,
   decodedSlope_of_model P hV hAlpha,
   rfl, rfl⟩

/-- Model premises, kept as named propositions so that none is hidden in a
definition. -/
structure LZPremises where
  /-- Two diabatic electronic states are retained. -/
  twoDiabaticStates : Prop
  /-- The diabatic energy difference is linear in time at the crossing. -/
  linearCrossing : Prop
  /-- The coupling is constant through the crossing. -/
  constantCoupling : Prop
  /-- A single isolated passage from `t = -infinity` to `t = +infinity`. -/
  singlePassage : Prop
  /-- The nuclear trajectory is prescribed, with no back-reaction. -/
  prescribedTrajectory : Prop
  /-- Dissipation, dephasing, and Stueckelberg interference are absent. -/
  noDissipationOrInterference : Prop

/-- Conjunction of the declared Landau-Zener premises. -/
def AllPremises (P : LZPremises) : Prop :=
  P.twoDiabaticStates ∧ P.linearCrossing ∧ P.constantCoupling ∧
    P.singlePassage ∧ P.prescribedTrajectory ∧ P.noDissipationOrInterference

/-- Definitional unfolding of the crossing-gap formula. -/
theorem crossingGap_iff (P : LZParameters) :
    crossingGap P = 2 * |P.coupling| :=
  rfl

/-- A reduced-unit parameter point with a nonnegligible diabatic probability. -/
def reducedUnitWitness : LZParameters where
  coupling := 0.1
  slope := 1
  hbar := 1
  hbar_pos := by norm_num
  slope_ne_zero := by norm_num

/-- A second reduced-unit point with the same coupling and a tenfold slope. -/
def reducedUnitFastWitness : LZParameters where
  coupling := 0.1
  slope := 10
  hbar := 1
  hbar_pos := by norm_num
  slope_ne_zero := by norm_num

example : reducedUnitWitness.coupling = 0.1 := rfl

example : reducedUnitFastWitness.slope = 10 := rfl

end CompChemGenealogy.Theories.LZ
