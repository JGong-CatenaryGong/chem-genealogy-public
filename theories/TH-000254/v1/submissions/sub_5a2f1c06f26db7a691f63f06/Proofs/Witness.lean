import Statements
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and nontriviality checks (TH-000254)

A two-morphology witness family realizes both signs of the aggregation
response from the same reference rates `(k_r, k_nr) = (1, 1)`:

* morphology `0` increases only the aggregation radiative rate, giving
  `Δ_0 = 2/3 - 1/2 = 1/6 > 0`;
* morphology `1` increases only the aggregation nonradiative rate, giving
  `Δ_1 = 1/3 - 1/2 = -1/6 < 0`.

The family therefore shows that the hypotheses of
`AIEMORPH.response_sign_criterion` are jointly satisfiable, that the two
sign branches of the criterion are nonvacuous, and that morphology alone
does not force a sign: the same reference state can produce either sign
depending on which channel changes.  The two signs are opposite, so this
witness makes no universal-ordering claim.
-/

namespace AIEMORPH

/-- Witness radiative rates.  The reference rate is `1` in both morphologies;
the aggregation rate is `2` in morphology `0` (radiative enhancement) and `1`
in morphology `1` (radiative channel unchanged). -/
def witnessKr (m : Fin 2) (s : Env) : ℝ :=
  match s with
  | Env.ref => 1
  | Env.agg => if m = 0 then 2 else 1

/-- Witness total nonradiative rates.  The reference rate is `1` in both
morphologies; the aggregation rate is `1` in morphology `0` (nonradiative
channel unchanged) and `2` in morphology `1` (nonradiative enhancement). -/
def witnessKnr (m : Fin 2) (s : Env) : ℝ :=
  match s with
  | Env.ref => 1
  | Env.agg => if m = 0 then 1 else 2

/-- The witness family satisfies the card's positivity and nonnegativity
hypotheses for every morphology and every environment. -/
theorem witness_admissible :
    (∀ m s, 0 < witnessKr m s) ∧ (∀ m s, 0 ≤ witnessKnr m s) := by
  constructor
  · intro m s
    cases s with
    | ref => simp [witnessKr]
    | agg =>
      simp only [witnessKr]
      split_ifs <;> norm_num
  · intro m s
    cases s with
    | ref => simp [witnessKnr]
    | agg =>
      simp only [witnessKnr]
      split_ifs <;> norm_num

/-- Response at morphology `0`: `Φ_agg = 2/3`, `Φ_ref = 1/2`, hence
`Δ_0 = 1/6`. -/
theorem witness_response_zero :
    responseAt witnessKr witnessKnr (0 : Fin 2) = (1 : ℝ) / 6 := by
  simp [responseAt, delta, phi, witnessKr, witnessKnr]
  norm_num

/-- Response at morphology `1`: `Φ_agg = 1/3`, `Φ_ref = 1/2`, hence
`Δ_1 = -1/6`. -/
theorem witness_response_one :
    responseAt witnessKr witnessKnr (1 : Fin 2) = (-1 : ℝ) / 6 := by
  simp [responseAt, delta, phi, witnessKr, witnessKnr]
  norm_num

/-- The positive sign branch is realized by morphology `0`. -/
theorem witness_response_positive :
    0 < responseAt witnessKr witnessKnr (0 : Fin 2) := by
  rw [witness_response_zero]
  norm_num

/-- The negative sign branch is realized by morphology `1`. -/
theorem witness_response_negative :
    responseAt witnessKr witnessKnr (1 : Fin 2) < 0 := by
  rw [witness_response_one]
  norm_num

/-- The discriminant of morphology `0` is `2*1 - 1*1 = 1 > 0`. -/
theorem witness_discriminant_zero :
    discriminantAt witnessKr witnessKnr (0 : Fin 2) = 1 := by
  simp [discriminantAt, discriminant, witnessKr, witnessKnr]
  norm_num

/-- The discriminant of morphology `1` is `1*1 - 1*2 = -1 < 0`. -/
theorem witness_discriminant_one :
    discriminantAt witnessKr witnessKnr (1 : Fin 2) = -1 := by
  simp [discriminantAt, discriminant, witnessKr, witnessKnr]
  norm_num

/-- The main sign criterion instantiated at the witness family.  Both opposite
signs are obtained from the same reference state by changing different
channels, so the criterion's hypotheses are satisfiable and its two strict
branches are nonvacuous. -/
theorem witness_main_instance :
    0 < responseAt witnessKr witnessKnr (0 : Fin 2) ∧
      responseAt witnessKr witnessKnr (1 : Fin 2) < 0 := by
  have hadm := witness_admissible
  constructor
  · rw [(response_sign_criterion witnessKr witnessKnr hadm.1 hadm.2
      (0 : Fin 2)).1]
    norm_num [witnessKr, witnessKnr]
  · rw [(response_sign_criterion witnessKr witnessKnr hadm.1 hadm.2
      (1 : Fin 2)).2.2]
    norm_num [witnessKr, witnessKnr]

/-- The two one-channel changes used by the witness family, written directly
on the four-rate response: increasing the aggregation radiative rate from
`(1,1)` to `(2,1)` gives `Δ = 1/6 > 0`, while increasing the aggregation
nonradiative rate from `(1,1)` to `(1,2)` gives `Δ = -1/6 < 0`. -/
theorem witness_channel_sign_switch :
    0 < delta 2 1 1 1 ∧ delta 1 2 1 1 < 0 := by
  constructor <;> norm_num [delta, phi]

/-- A witness for the equality branch: the rates `(1,2)` for aggregation and
`(2,4)` for the reference give equal yields and a zero discriminant. -/
theorem witness_delta_zero :
    delta 1 2 2 4 = 0 ∧ discriminant 1 2 2 4 = 0 := by
  constructor <;> norm_num [delta, phi, discriminant]

end AIEMORPH
