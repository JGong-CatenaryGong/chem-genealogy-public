import ChemLean.Kernel.Units
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Interface copy of TH-000254 (version 1) — left
Source theory: Polymorph and Amorphous Morphology Mechanism Selection / 晶型与无定形形态的机制选择
Accepted submission: `sub_5a2f1c06f26db7a691f63f06`; repo path: `theories/TH-000254/v1/submissions/sub_5a2f1c06f26db7a691f63f06`; repo commit: `6445f5fd5f0dcdb926319bebae31ff6b419ca792`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained and no endpoint declaration is altered.
-/


/-! ### Copied verbatim from `Definitions.lean` -/


/-!
# Morphology-resolved emission-yield response: definitions (TH-000254)

This file fixes the agent-specified objects of the theory card
"Polymorph and Amorphous Morphology Mechanism Selection" (AIE-MORPH).

For each morphology `m` and environment `s ∈ {ref, agg}` the card prescribes
radiative rates `k_{r,m,s} > 0` and total nonradiative rates
`k_{nr,m,s} ≥ 0`, both expressed in one common inverse-time unit.  The
emission yield is the branching ratio `Φ = k_r / (k_r + k_nr)` and the
morphology-resolved aggregation response is `Δ = Φ_agg - Φ_ref`.  The signed
discriminant `D = k_{r,agg} k_{nr,ref} - k_{r,ref} k_{nr,agg}` is the object
whose sign is compared in the exact criterion.

The environment type `Env` has exactly the two constructors `ref` and `agg`.
The rate family is indexed by an arbitrary morphology type `M`; no structure,
topology, or ordering on `M` is needed.  The unit convention is documented by
`rateConvention`, which reuses the shared kernel record
`ChemLean.Kernel.QuantityConvention`.
-/

namespace AIEMORPH

open ChemLean.Kernel

/-- The two environments compared in the theory card: a reference environment
`ref` and an aggregated environment `agg`. -/
inductive Env where
  | ref
  | agg
  deriving DecidableEq, Repr

/-- Emission quantum yield `Φ = k_r / (k_r + k_nr)` for a pair of radiative
and total nonradiative rates given in the same inverse-time unit. -/
noncomputable def phi (kr knr : ℝ) : ℝ :=
  kr / (kr + knr)

/-- Morphology-resolved aggregation response `Δ = Φ_agg - Φ_ref` for a single
morphology described by its four rates. -/
noncomputable def delta (krAgg knrAgg krRef knrRef : ℝ) : ℝ :=
  phi krAgg knrAgg - phi krRef knrRef

/-- Signed discriminant `D = k_{r,agg} k_{nr,ref} - k_{r,ref} k_{nr,agg}`.
Its sign is the exact sign of the response whenever the two denominators are
positive. -/
def discriminant (krAgg knrAgg krRef knrRef : ℝ) : ℝ :=
  krAgg * knrRef - krRef * knrAgg

/-- Morphology-resolved response of a rate family indexed by morphologies
`M` and environments `Env`, evaluated at morphology `m`. -/
noncomputable def responseAt {M : Type*} (kr knr : M → Env → ℝ) (m : M) : ℝ :=
  delta (kr m Env.agg) (knr m Env.agg) (kr m Env.ref) (knr m Env.ref)

/-- Signed discriminant of a rate family, evaluated at morphology `m`. -/
def discriminantAt {M : Type*} (kr knr : M → Env → ℝ) (m : M) : ℝ :=
  discriminant (kr m Env.agg) (knr m Env.agg) (kr m Env.ref) (knr m Env.ref)

/-- Units and reference convention of the rate-competition criterion, reusing
the shared kernel `ChemLean.Kernel.QuantityConvention`.  All rates share one
inverse-time unit; the yield and the response are dimensionless, while the
discriminant carries squared rate units.  No thermodynamic standard state is
used. -/
def rateConvention : QuantityConvention where
  symbol := "k_{r,m,s}, k_{nr,m,s}, Φ_{m,s}, Δ_m, D_m"
  unit := "rates in one common inverse-time unit (e.g. s⁻¹); Φ and Δ dimensionless; D has squared rate units"
  reference := "agent-specified morphology-resolved rate-competition criterion; no thermodynamic standard state"

end AIEMORPH


/-! ### Copied verbatim from `Statements.lean` -/


/-!
# Morphology-resolved emission-yield response: statements and proofs (TH-000254)

The theory card states an exact sign criterion for the change of the emission
yield between the reference environment `ref` and the aggregated environment
`agg`.  For each morphology `m` the card prescribes rates
`k_{r,m,s} > 0`, `k_{nr,m,s} ≥ 0` in one common inverse-time unit, defines
`Φ_{m,s} = k_{r,m,s}/(k_{r,m,s}+k_{nr,m,s})` and
`Δ_m = Φ_{m,agg} - Φ_{m,ref}`, and asserts the equivalences

* `Δ_m > 0  ↔ k_{r,m,agg} k_{nr,m,ref} > k_{r,m,ref} k_{nr,m,agg}`,
* `Δ_m = 0  ↔ k_{r,m,agg} k_{nr,m,ref} = k_{r,m,ref} k_{nr,m,agg}`,
* `Δ_m < 0  ↔ k_{r,m,agg} k_{nr,m,ref} < k_{r,m,ref} k_{nr,m,agg}`.

The main theorem `AIEMORPH.response_sign_criterion` proves exactly these three
equivalences for an arbitrary rate family and morphology.  Clearing the two
positive denominators gives the algebraic identity
`Δ_m = D_m / ((k_r,agg + k_nr,agg)(k_r,ref + k_nr,ref))` with the signed
discriminant `D_m = k_{r,m,agg} k_{nr,m,ref} - k_{r,m,ref} k_{nr,m,agg}`; the
sign of the denominator is positive, so the sign of `Δ_m` equals the sign of
`D_m`.  This identity is the formal content of the card's statement that the
two rate contributions are separated by the discriminant.

The card's qualitative corollary that a morphology can switch the sign of the
aggregation response by changing either the radiative or the nonradiative
channel is formalized as `AIEMORPH.channel_sign_switch`, an existential
statement; the parametric versions in
`AIEMORPH.channel_sign_switch_of_positive_reference` show the two one-channel
directions separately.  The boundary result
`AIEMORPH.response_nonpos_of_zero_reference_nonradiative` records that a
positive response is impossible when the reference nonradiative rate is zero,
where the reference yield already equals one.

No universal ordering of crystalline, amorphous, defect-rich, or
surface-dominated forms is asserted anywhere in this file.  The rates are
primitive inputs; changes of absorption, excited-state populations,
measurement gains, species identity, and individual nonradiative pathways are
outside the model.  These exclusions are recorded in `report.json`.
-/

namespace AIEMORPH

noncomputable section

/-! ## Denominator clearing and the sign criterion -/

/-- Clearing the two positive denominators: the response equals the signed
discriminant divided by the product of the two positive denominator sums. -/
theorem delta_eq_discriminant_div (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d) :
    delta a b c d = discriminant a b c d / ((a + b) * (c + d)) := by
  have h1 : a + b ≠ 0 := (add_pos_of_pos_of_nonneg ha hb).ne'
  have h2 : c + d ≠ 0 := (add_pos_of_pos_of_nonneg hc hd).ne'
  simp only [delta, phi, discriminant]
  field_simp
  ring

/-- The exact sign criterion for one morphology with rates `a, b` in the
aggregated environment and `c, d` in the reference environment.  The positive
denominators let the sign of `Δ` be read from the discriminant product
comparison. -/
theorem response_sign_of_rates (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 ≤ d) :
    (0 < delta a b c d ↔ c * b < a * d) ∧
    (delta a b c d = 0 ↔ a * d = c * b) ∧
    (delta a b c d < 0 ↔ a * d < c * b) := by
  have h1 : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have h2 : 0 < c + d := add_pos_of_pos_of_nonneg hc hd
  have hP : 0 < (a + b) * (c + d) := mul_pos h1 h2
  have hΔ := delta_eq_discriminant_div a b c d ha hb hc hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hΔ, div_pos_iff_of_pos_right hP]
    exact sub_pos
  · rw [hΔ, div_eq_zero_iff]
    simp only [hP.ne', or_false]
    exact sub_eq_zero
  · rw [hΔ, div_neg_iff]
    constructor
    · rintro (⟨hDpos, hPneg⟩ | ⟨hDneg, _⟩)
      · exact absurd hP (not_lt_of_gt hPneg)
      · exact sub_neg.mp hDneg
    · intro h
      exact Or.inr ⟨sub_neg.mpr h, hP⟩

/-- The exact sign criterion of the theory card, formulated for an arbitrary
morphology-indexed rate family and for every morphology `m`. -/
theorem response_sign_criterion {M : Type*} (kr knr : M → Env → ℝ)
    (hkr : ∀ m s, 0 < kr m s) (hknr : ∀ m s, 0 ≤ knr m s) (m : M) :
    (0 < responseAt kr knr m ↔
        kr m Env.agg * knr m Env.ref > kr m Env.ref * knr m Env.agg) ∧
    (responseAt kr knr m = 0 ↔
        kr m Env.agg * knr m Env.ref = kr m Env.ref * knr m Env.agg) ∧
    (responseAt kr knr m < 0 ↔
        kr m Env.agg * knr m Env.ref < kr m Env.ref * knr m Env.agg) := by
  have h := response_sign_of_rates (kr m Env.agg) (knr m Env.agg)
    (kr m Env.ref) (knr m Env.ref) (hkr m Env.agg) (hknr m Env.agg)
    (hkr m Env.ref) (hknr m Env.ref)
  simpa [responseAt, delta] using h

/-- The same exact sign criterion written with the signed discriminant
`D_m = k_{r,m,agg} k_{nr,m,ref} - k_{r,m,ref} k_{nr,m,agg}`. -/
theorem discriminant_sign_criterion {M : Type*} (kr knr : M → Env → ℝ)
    (hkr : ∀ m s, 0 < kr m s) (hknr : ∀ m s, 0 ≤ knr m s) (m : M) :
    (0 < responseAt kr knr m ↔ 0 < discriminantAt kr knr m) ∧
    (responseAt kr knr m = 0 ↔ discriminantAt kr knr m = 0) ∧
    (responseAt kr knr m < 0 ↔ discriminantAt kr knr m < 0) := by
  have h := response_sign_criterion kr knr hkr hknr m
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp only [discriminantAt, discriminant]
    exact sub_pos.symm
  · rw [h.2.1]
    simp only [discriminantAt, discriminant]
    exact sub_eq_zero.symm
  · rw [h.2.2]
    simp only [discriminantAt, discriminant]
    exact sub_neg.symm

/-- The morphology-resolved response is the signed discriminant divided by the
product of the two positive denominator sums.  Thus all rate-channel
information relevant to the sign is contained in `D_m`, while the two
denominators only contribute a strictly positive factor. -/
theorem responseAt_eq_discriminantAt_div {M : Type*} (kr knr : M → Env → ℝ)
    (hkr : ∀ m s, 0 < kr m s) (hknr : ∀ m s, 0 ≤ knr m s) (m : M) :
    responseAt kr knr m =
      discriminantAt kr knr m /
        ((kr m Env.agg + knr m Env.agg) * (kr m Env.ref + knr m Env.ref)) :=
  delta_eq_discriminant_div (kr m Env.agg) (knr m Env.agg) (kr m Env.ref)
    (knr m Env.ref) (hkr m Env.agg) (hknr m Env.agg) (hkr m Env.ref)
    (hknr m Env.ref)

/-! ## Channel monotonicity and sign switching -/

/-- With the other rates fixed, the yield is strictly increasing in the
radiative rate whenever the nonradiative rate is positive. -/
theorem phi_strictMono_kr {kr₁ kr₂ knr : ℝ} (hkr₁ : 0 < kr₁) (h : kr₁ < kr₂)
    (hknr : 0 < knr) : phi kr₁ knr < phi kr₂ knr := by
  have hden₁ : 0 < kr₁ + knr := add_pos hkr₁ hknr
  have hden₂ : 0 < kr₂ + knr := add_pos (lt_trans hkr₁ h) hknr
  unfold phi
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith [mul_lt_mul_of_pos_left h hknr]

/-- With the other rates fixed, the yield is strictly decreasing in the total
nonradiative rate whenever the radiative rate is positive. -/
theorem phi_strictAnti_knr {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 ≤ knr₁)
    (h : knr₁ < knr₂) : phi kr knr₂ < phi kr knr₁ := by
  have hknr₂ : 0 ≤ knr₂ := le_of_lt (lt_of_le_of_lt hknr₁ h)
  have hden₁ : 0 < kr + knr₁ := add_pos_of_pos_of_nonneg hkr hknr₁
  have hden₂ : 0 < kr + knr₂ := add_pos_of_pos_of_nonneg hkr hknr₂
  unfold phi
  rw [div_lt_div_iff₀ hden₂ hden₁]
  nlinarith [mul_lt_mul_of_pos_left h hkr]

/-- Changing only the aggregation radiative rate upward from a positive
reference state can make the aggregation response strictly positive. -/
theorem sign_switch_radiative {krRef knrRef : ℝ} (hkr : 0 < krRef)
    (hknr : 0 < knrRef) :
    ∃ krAgg : ℝ, krRef < krAgg ∧ 0 < delta krAgg knrRef krRef knrRef := by
  refine ⟨krRef + 1, by linarith, ?_⟩
  have hphi : phi krRef knrRef < phi (krRef + 1) knrRef :=
    phi_strictMono_kr hkr (by linarith) hknr
  have hΔ : delta (krRef + 1) knrRef krRef knrRef =
      phi (krRef + 1) knrRef - phi krRef knrRef := rfl
  rw [hΔ]
  linarith

/-- Changing only the aggregation nonradiative rate upward from a reference
state with nonnegative nonradiative rate can make the aggregation response
strictly negative. -/
theorem sign_switch_nonradiative {krRef knrRef : ℝ} (hkr : 0 < krRef)
    (hknr : 0 ≤ knrRef) :
    ∃ knrAgg : ℝ, knrRef < knrAgg ∧ delta krRef knrAgg krRef knrRef < 0 := by
  refine ⟨knrRef + 1, by linarith, ?_⟩
  have hphi : phi krRef (knrRef + 1) < phi krRef knrRef :=
    phi_strictAnti_knr hkr hknr (by linarith)
  have hΔ : delta krRef (knrRef + 1) krRef knrRef =
      phi krRef (knrRef + 1) - phi krRef knrRef := rfl
  rw [hΔ]
  linarith

/-- Parametric form of the two one-channel sign switches from a reference
state whose radiative and nonradiative rates are both positive. -/
theorem channel_sign_switch_of_positive_reference {krRef knrRef : ℝ}
    (hkr : 0 < krRef) (hknr : 0 < knrRef) :
    (∃ krAgg : ℝ, krRef < krAgg ∧ 0 < delta krAgg knrRef krRef knrRef) ∧
    (∃ knrAgg : ℝ, knrRef < knrAgg ∧ delta krRef knrAgg krRef knrRef < 0) :=
  ⟨sign_switch_radiative hkr hknr,
    sign_switch_nonradiative hkr (le_of_lt hknr)⟩

/-- The card's qualitative corollary that a morphology can switch the sign of
the aggregation response by changing either the radiative or the nonradiative
channel, formalized as a closed existential statement over admissible rates.
One reference state is exhibited such that changing only the aggregation
radiative rate gives a positive response, while changing only the aggregation
nonradiative rate gives a negative response from that same reference state. -/
theorem channel_sign_switch :
    ∃ krRef knrRef : ℝ, 0 < krRef ∧ 0 < knrRef ∧
      (∃ krAgg : ℝ, krRef < krAgg ∧ 0 < delta krAgg knrRef krRef knrRef) ∧
      (∃ knrAgg : ℝ, knrRef < knrAgg ∧ delta krRef knrAgg krRef knrRef < 0) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  exact channel_sign_switch_of_positive_reference (krRef := 1) (knrRef := 1)
    (by norm_num) (by norm_num)

/-- Boundary observation: if the reference nonradiative rate is zero then the
reference yield is one, so no aggregation response can be positive.  This is
why the general one-channel sign-switch results assume a positive reference
nonradiative rate. -/
theorem response_nonpos_of_zero_reference_nonradiative (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    delta a b c 0 ≤ 0 := by
  have hden : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have hle : phi a b ≤ 1 := (div_le_one hden).mpr (by linarith)
  have href : phi c 0 = 1 := by
    unfold phi
    rw [add_zero]
    exact div_self (ne_of_gt hc)
  rw [delta, href]
  linarith

end

end AIEMORPH


/-! ### Copied verbatim from `Proofs/Witness.lean` -/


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
