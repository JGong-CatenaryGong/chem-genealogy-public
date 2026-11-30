import CompChemGenealogy.Core.Decoder
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
  M0 statement skeleton for restricted access to a conical intersection
  (RACI), version `raci-access-v1`.

  Scope (M0 decision D3): RACI is a model-scoped, conditionally sufficient
  mechanism class, not a general aggregation-induced-emission theorem. The
  phenomenon (`Phi_agg > Phi_sol`), the two-channel kinetic criterion
  (`R = k_nr/k_r` decreases), and the RACI mechanism are kept as separate
  predicates. A two-channel Jablonski kinetics record and a declared
  Arrhenius rate law are the only rate content in this skeleton. No numerical
  barrier, electronic-structure setting, or universal rate law is taken from
  the primary source.

  Domain conventions. For `TwoChannelKinetics`, `k_r > 0` and `k_nr >= 0`, so
  `Phi in (0,1]` and `R >= 0`; the interior bijection between `(Phi, tau)` and
  `(k_r, k_nr)` uses `k_nr > 0` and `Phi in (0,1)`. The sufficient mechanism
  chain holds `k_r`, `A_nr`, `T`, and `k_B` fixed, so an increased barrier
  lowers `k_nr` and then lowers `R` only under those fixed-rate premises.

  The numeric carrier is `Real`. No chemical claim is made by the definitions
  below; the card in `audit/theory-cards/RACI.json` is authoritative.
-/

noncomputable section

namespace CompChemGenealogy.Theories.RACI

open CompChemGenealogy.Core

/-- The maximal rate-only two-channel kinetics record: radiative and
nonradiative rate constants with their declared domains. -/
structure TwoChannelKinetics where
  /-- Radiative rate constant `k_r > 0`. -/
  kr : ℝ
  /-- Nonradiative rate constant `k_nr >= 0`. -/
  knr : ℝ
  /-- Positivity of the radiative rate. -/
  kr_pos : 0 < kr
  /-- Nonnegativity of the nonradiative rate. -/
  knr_nonneg : 0 ≤ knr

/-- Emission quantum yield `Phi = k_r / (k_r + k_nr)`. -/
def quantumYield (K : TwoChannelKinetics) : ℝ :=
  K.kr / (K.kr + K.knr)

/-- Lifetime `tau = 1 / (k_r + k_nr)`. -/
def lifetime (K : TwoChannelKinetics) : ℝ :=
  1 / (K.kr + K.knr)

/-- Competition ratio `R = k_nr / k_r`, a derived quantity. -/
def competitionRatio (K : TwoChannelKinetics) : ℝ :=
  K.knr / K.kr

/-- The quantum yield is strictly positive on the declared domain. -/
theorem quantumYield_pos (K : TwoChannelKinetics) : 0 < quantumYield K := by
  unfold quantumYield
  apply div_pos K.kr_pos
  linarith [K.kr_pos, K.knr_nonneg]

/-- The quantum yield is at most one on the declared domain. -/
theorem quantumYield_le_one (K : TwoChannelKinetics) : quantumYield K ≤ 1 := by
  unfold quantumYield
  rw [div_le_one]
  · linarith [K.knr_nonneg]
  · linarith [K.kr_pos, K.knr_nonneg]

/-- The interior quantum-yield bijection: `Phi < 1` exactly when `k_nr > 0`. -/
theorem quantumYield_lt_one_iff (K : TwoChannelKinetics) :
    quantumYield K < 1 ↔ 0 < K.knr := by
  unfold quantumYield
  rw [div_lt_one]
  · constructor <;> intro h <;> linarith
  · linarith [K.kr_pos, K.knr_nonneg]

/-- The lifetime is strictly positive on the declared domain. -/
theorem lifetime_pos (K : TwoChannelKinetics) : 0 < lifetime K := by
  unfold lifetime
  exact one_div_pos.mpr (by linarith [K.kr_pos, K.knr_nonneg])

/-- The competition ratio is nonnegative on the declared domain. -/
theorem competitionRatio_nonneg (K : TwoChannelKinetics) :
    0 ≤ competitionRatio K := by
  unfold competitionRatio
  exact div_nonneg K.knr_nonneg (le_of_lt K.kr_pos)

/-- The quantum yield equals one exactly on the boundary `k_nr = 0`. -/
theorem quantumYield_eq_one_iff (K : TwoChannelKinetics) :
    quantumYield K = 1 ↔ K.knr = 0 := by
  constructor
  · intro hone
    by_contra hne
    have hpos : 0 < K.knr := lt_of_le_of_ne K.knr_nonneg (Ne.symm hne)
    have hlt : quantumYield K < 1 := (quantumYield_lt_one_iff K).mpr hpos
    linarith
  · intro hzero
    unfold quantumYield
    rw [hzero]
    field_simp [ne_of_gt K.kr_pos]
    try ring

/-- The declared exact `(Phi, tau)` observation channel. -/
def rateChannel : ExactChannel TwoChannelKinetics (ℝ × ℝ) where
  channelId := "raci.quantum-yield-lifetime"
  observe := fun K => (quantumYield K, lifetime K)

/-- The `(Phi, tau)` decoder. On the valid observation domain
`0 < Phi <= 1`, `0 < tau`, it returns `k_r = Phi/tau` and
`k_nr = (1 - Phi)/tau`. Off that domain it returns a fixed record; correctness
is claimed only on the declared subset, including the boundary `k_nr = 0`. -/
def decodeKinetics (observation : ℝ × ℝ) : TwoChannelKinetics :=
  if h : 0 < observation.1 ∧ observation.1 ≤ 1 ∧ 0 < observation.2 then
    { kr := observation.1 / observation.2
      knr := (1 - observation.1) / observation.2
      kr_pos := div_pos h.1 h.2.2
      knr_nonneg := div_nonneg (sub_nonneg.mpr h.2.1) (le_of_lt h.2.2) }
  else
    { kr := 1, knr := 0, kr_pos := by norm_num, knr_nonneg := by norm_num }

/-- The generic decoder for the `(Phi, tau)` channel. -/
def rateDecoder : Decoder rateChannel where
  decode := decodeKinetics

/-- The decoder inverts the `(Phi, tau)` channel on the closed domain
`0 <= k_nr`. The boundary `k_nr = 0` decodes to `Phi = 1` and finite `tau`.
This is the exact rate-only identifiability statement; `Phi` alone is not
enough. -/
theorem rateDecoder_correctOn :
    rateDecoder.CorrectOn {K : TwoChannelKinetics | 0 ≤ K.knr} := by
  intro K hK
  have hphi_pos : 0 < quantumYield K := quantumYield_pos K
  have hphi_le : quantumYield K ≤ 1 := quantumYield_le_one K
  have htau_pos : 0 < lifetime K := lifetime_pos K
  have hcond : 0 < quantumYield K ∧ quantumYield K ≤ 1 ∧ 0 < lifetime K :=
    ⟨hphi_pos, hphi_le, htau_pos⟩
  change decodeKinetics (rateChannel.observe K) = K
  unfold decodeKinetics rateChannel
  simp only
  rw [dif_pos hcond]
  cases K with
  | mk kr knr kr_pos knr_nonneg =>
    simp only [quantumYield, lifetime]
    rw [TwoChannelKinetics.mk.injEq]
    have hsum : kr + knr ≠ 0 := ne_of_gt (by linarith [kr_pos, knr_nonneg])
    constructor
    · field_simp [hsum]
    · field_simp [hsum]
      try ring

/-- Image correctness of the `(Phi, tau)` decoder, including the fact that the
decoded rates remain in the interior domain. -/
theorem rateDecoder_correctOnImage :
    rateDecoder.CorrectOnImage {K : TwoChannelKinetics | 0 ≤ K.knr} :=
  Decoder.correctOnImage_of_correctOn rateDecoder _ rateDecoder_correctOn

/-- The explicit decoded radiative rate `k_r = Phi/tau`. -/
def decodedKr (phi tau : ℝ) : ℝ := phi / tau

/-- The explicit decoded nonradiative rate `k_nr = (1 - Phi)/tau`. -/
def decodedKnr (phi tau : ℝ) : ℝ := (1 - phi) / tau

/-- Explicit `(Phi, tau)` decoder correctness for `k_r`. -/
theorem decodedKr_eq (K : TwoChannelKinetics) (hK : 0 ≤ K.knr) :
    decodedKr (quantumYield K) (lifetime K) = K.kr := by
  unfold decodedKr quantumYield lifetime
  have hsum : K.kr + K.knr ≠ 0 := ne_of_gt (by linarith [K.kr_pos, K.knr_nonneg])
  field_simp [hsum]

/-- Explicit `(Phi, tau)` decoder correctness for `k_nr`. -/
theorem decodedKnr_eq (K : TwoChannelKinetics) (hK : 0 ≤ K.knr) :
    decodedKnr (quantumYield K) (lifetime K) = K.knr := by
  unfold decodedKnr quantumYield lifetime
  have hsum : K.kr + K.knr ≠ 0 := ne_of_gt (by linarith [K.kr_pos, K.knr_nonneg])
  field_simp [hsum]
  try ring

/-- Explicit `(Phi, tau)` decoder correctness as a pair recovery statement. -/
theorem rateDecoder_recovers_rates (K : TwoChannelKinetics) (hK : 0 ≤ K.knr) :
    decodedKr (quantumYield K) (lifetime K) = K.kr ∧
    decodedKnr (quantumYield K) (lifetime K) = K.knr :=
  ⟨decodedKr_eq K hK, decodedKnr_eq K hK⟩

/-- A negative, exact statement: `Phi` alone does not identify the two rates,
because two kinetics records can share `Phi` and differ in `tau`. -/
def PhiAloneNonIdentifiable : Prop :=
  ∃ K1 K2 : TwoChannelKinetics,
    quantumYield K1 = quantumYield K2 ∧ lifetime K1 ≠ lifetime K2

/-- Landscape-side parameters of the RACI mechanism class, with positivity
fields for the rate constants and the thermal denominator. -/
structure RACIState where
  /-- Radiative rate constant `k_r > 0`. -/
  kr : ℝ
  /-- Nonradiative prefactor `A_nr > 0`. -/
  A_nr : ℝ
  /-- Accessibility barrier `Delta_access > 0`. -/
  accessBarrier : ℝ
  /-- Declared distortion coordinate of the restricting mode. -/
  distortion : ℝ
  /-- Temperature in K. -/
  temperature : ℝ
  /-- Boltzmann constant in eV per K. -/
  kB : ℝ
  /-- Positivity of `k_r`. -/
  kr_pos : 0 < kr
  /-- Positivity of `A_nr`. -/
  A_nr_pos : 0 < A_nr
  /-- Positivity of `Delta_access` for the RACI regime. -/
  accessBarrier_pos : 0 < accessBarrier
  /-- Positivity of the temperature. -/
  temperature_pos : 0 < temperature
  /-- Positivity of `k_B`. -/
  kB_pos : 0 < kB

/-- Declared Arrhenius rate law `k_nr = A_nr exp(-Delta_access / (k_B T))`. -/
def knr (S : RACIState) : ℝ :=
  S.A_nr * Real.exp (- (S.accessBarrier / (S.kB * S.temperature)))

/-- The Arrhenius rate is strictly positive on the declared domain. -/
theorem knr_pos (S : RACIState) : 0 < knr S := by
  unfold knr
  exact mul_pos S.A_nr_pos (Real.exp_pos _)

/-- The rate-only record induced by a RACI state. -/
def toKinetics (S : RACIState) : TwoChannelKinetics where
  kr := S.kr
  knr := knr S
  kr_pos := S.kr_pos
  knr_nonneg := le_of_lt (knr_pos S)

/-- The RACI mechanism premises. The chain is conditionally sufficient and
holds `k_r`, `A_nr`, `T`, and `k_B` fixed; the arrows are named premises, not a
theorem about a molecule. -/
structure RACIMechanism (sol agg : RACIState) : Prop where
  /-- The radiative rate is held fixed between the two phases. -/
  kr_eq : sol.kr = agg.kr
  /-- The nonradiative prefactor is held fixed. -/
  A_nr_eq : sol.A_nr = agg.A_nr
  /-- The temperature is held fixed. -/
  temperature_eq : sol.temperature = agg.temperature
  /-- The Boltzmann constant is held fixed. -/
  kB_eq : sol.kB = agg.kB
  /-- Restricted access: the aggregate raises the accessibility barrier. -/
  barrierIncreased : sol.accessBarrier < agg.accessBarrier
  /-- The restricting distortion coordinate is smaller in the aggregate. -/
  distortionRestricted : agg.distortion < sol.distortion

/-- Fixed-prefactor monotonicity: with `A_nr`, `T`, and `k_B` fixed, an
increased accessibility barrier strictly lowers `k_nr`. -/
theorem knr_lt_of_barrier_lt {sol agg : RACIState}
    (hA : sol.A_nr = agg.A_nr) (hT : sol.temperature = agg.temperature)
    (hkB : sol.kB = agg.kB) (h : sol.accessBarrier < agg.accessBarrier) :
    knr agg < knr sol := by
  have hden : 0 < sol.kB * sol.temperature := mul_pos sol.kB_pos sol.temperature_pos
  have harg : - (agg.accessBarrier / (sol.kB * sol.temperature)) <
      - (sol.accessBarrier / (sol.kB * sol.temperature)) := by
    have hdiv : sol.accessBarrier / (sol.kB * sol.temperature) <
        agg.accessBarrier / (sol.kB * sol.temperature) :=
      div_lt_div_of_pos_right h hden
    linarith
  have hexp : Real.exp (- (agg.accessBarrier / (sol.kB * sol.temperature))) <
      Real.exp (- (sol.accessBarrier / (sol.kB * sol.temperature))) :=
    Real.exp_lt_exp.mpr harg
  calc
    knr agg = agg.A_nr * Real.exp (- (agg.accessBarrier / (agg.kB * agg.temperature))) := rfl
    _ = sol.A_nr * Real.exp (- (agg.accessBarrier / (sol.kB * sol.temperature))) := by
      rw [hA, hkB, hT]
    _ < sol.A_nr * Real.exp (- (sol.accessBarrier / (sol.kB * sol.temperature))) :=
      mul_lt_mul_of_pos_left hexp sol.A_nr_pos
    _ = knr sol := rfl

/-- Fixed-prefactor monotonicity, non-strict form. -/
theorem knr_le_of_barrier_le {sol agg : RACIState}
    (hA : sol.A_nr = agg.A_nr) (hT : sol.temperature = agg.temperature)
    (hkB : sol.kB = agg.kB) (h : sol.accessBarrier ≤ agg.accessBarrier) :
    knr agg ≤ knr sol := by
  have hden : 0 < sol.kB * sol.temperature := mul_pos sol.kB_pos sol.temperature_pos
  have harg : - (agg.accessBarrier / (sol.kB * sol.temperature)) ≤
      - (sol.accessBarrier / (sol.kB * sol.temperature)) := by
    have hdiv : sol.accessBarrier / (sol.kB * sol.temperature) ≤
        agg.accessBarrier / (sol.kB * sol.temperature) :=
      div_le_div_of_nonneg_right h (le_of_lt hden)
    linarith
  have hexp : Real.exp (- (agg.accessBarrier / (sol.kB * sol.temperature))) ≤
      Real.exp (- (sol.accessBarrier / (sol.kB * sol.temperature))) :=
    Real.exp_le_exp.mpr harg
  calc
    knr agg = agg.A_nr * Real.exp (- (agg.accessBarrier / (agg.kB * agg.temperature))) := rfl
    _ = sol.A_nr * Real.exp (- (agg.accessBarrier / (sol.kB * sol.temperature))) := by
      rw [hA, hkB, hT]
    _ ≤ sol.A_nr * Real.exp (- (sol.accessBarrier / (sol.kB * sol.temperature))) :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt sol.A_nr_pos)
    _ = knr sol := rfl

/-- With `A_nr`, `T`, and `k_B` fixed, the strict order of `k_nr` is exactly
the strict order of the accessibility barrier. -/
theorem knr_lt_iff_barrier_lt {sol agg : RACIState}
    (hA : sol.A_nr = agg.A_nr) (hT : sol.temperature = agg.temperature)
    (hkB : sol.kB = agg.kB) :
    knr agg < knr sol ↔ sol.accessBarrier < agg.accessBarrier := by
  constructor
  · intro hknr
    by_contra hnot
    have hle : agg.accessBarrier ≤ sol.accessBarrier := le_of_not_gt hnot
    have hleknr : knr sol ≤ knr agg :=
      knr_le_of_barrier_le hA.symm hT.symm hkB.symm hle
    linarith
  · intro hbarrier
    exact knr_lt_of_barrier_lt hA hT hkB hbarrier

/-- With `k_r`, `A_nr`, `T`, and `k_B` fixed, an increased barrier lowers
`k_nr`. -/
theorem mechanism_knr_lt {sol agg : RACIState} (h : RACIMechanism sol agg) :
    knr agg < knr sol :=
  knr_lt_of_barrier_lt h.A_nr_eq h.temperature_eq h.kB_eq h.barrierIncreased

/-- With `k_r` held fixed and positive, the lower `k_nr` lowers `R`. -/
theorem mechanism_ratio_lt {sol agg : RACIState} (h : RACIMechanism sol agg) :
    competitionRatio (toKinetics agg) < competitionRatio (toKinetics sol) := by
  have hk : knr agg < knr sol := mechanism_knr_lt h
  change knr agg / agg.kr < knr sol / sol.kr
  rw [h.kr_eq]
  exact div_lt_div_of_pos_right hk agg.kr_pos

/-- With `k_r` held fixed and positive, the lower `k_nr` raises the quantum
yield. -/
theorem mechanism_quantumYield_gt {sol agg : RACIState} (h : RACIMechanism sol agg) :
    quantumYield (toKinetics sol) < quantumYield (toKinetics agg) := by
  have hk : knr agg < knr sol := mechanism_knr_lt h
  change sol.kr / (sol.kr + knr sol) < agg.kr / (agg.kr + knr agg)
  rw [← h.kr_eq]
  have hdenAgg : 0 < sol.kr + knr agg := by linarith [sol.kr_pos, knr_pos agg]
  have hdenLt : sol.kr + knr agg < sol.kr + knr sol := by linarith
  exact div_lt_div_of_pos_left sol.kr_pos hdenAgg hdenLt

/-- With `k_r` held fixed and positive, the lower `k_nr` lengthens the
lifetime. -/
theorem mechanism_lifetime_gt {sol agg : RACIState} (h : RACIMechanism sol agg) :
    lifetime (toKinetics sol) < lifetime (toKinetics agg) := by
  have hk : knr agg < knr sol := mechanism_knr_lt h
  change 1 / (sol.kr + knr sol) < 1 / (agg.kr + knr agg)
  rw [← h.kr_eq]
  have hdenAgg : 0 < sol.kr + knr agg := by linarith [sol.kr_pos, knr_pos agg]
  have hdenLt : sol.kr + knr agg < sol.kr + knr sol := by linarith
  exact one_div_lt_one_div_of_lt hdenAgg hdenLt

/-- The induced kinetics record of a RACI state lies in the strict interior
`Phi < 1`. -/
theorem toKinetics_quantumYield_lt_one (S : RACIState) :
    quantumYield (toKinetics S) < 1 :=
  (quantumYield_lt_one_iff (toKinetics S)).mpr (knr_pos S)

/-- Definitional unfolding of the quantum-yield formula. -/
theorem quantumYield_iff (K : TwoChannelKinetics) :
    quantumYield K = K.kr / (K.kr + K.knr) :=
  rfl

/-- Definitional unfolding of the competition-ratio formula. -/
theorem competitionRatio_iff (K : TwoChannelKinetics) :
    competitionRatio K = K.knr / K.kr :=
  rfl

/-- Solution-phase illustrative point: barrier 0.10 eV. -/
def solutionWitness : RACIState where
  kr := 1.0e8
  A_nr := 1.0e12
  accessBarrier := 0.10
  distortion := 1.0
  temperature := 298.15
  kB := 8.617333262e-5
  kr_pos := by norm_num
  A_nr_pos := by norm_num
  accessBarrier_pos := by norm_num
  temperature_pos := by norm_num
  kB_pos := by norm_num

/-- Aggregate-phase illustrative point: barrier 0.25 eV. -/
def aggregateWitness : RACIState where
  kr := 1.0e8
  A_nr := 1.0e12
  accessBarrier := 0.25
  distortion := 0.4
  temperature := 298.15
  kB := 8.617333262e-5
  kr_pos := by norm_num
  A_nr_pos := by norm_num
  accessBarrier_pos := by norm_num
  temperature_pos := by norm_num
  kB_pos := by norm_num

/-- A kinetics record with `Phi = 1/2`. -/
def equalYieldWitness : TwoChannelKinetics where
  kr := 1
  knr := 1
  kr_pos := by norm_num
  knr_nonneg := by norm_num

/-- The doubled-rate record with the same `Phi = 1/2` and a different `tau`. -/
def equalYieldDoubleWitness : TwoChannelKinetics where
  kr := 2
  knr := 2
  kr_pos := by norm_num
  knr_nonneg := by norm_num

/-- Fully proved witness for `PhiAloneNonIdentifiable`. -/
theorem phiAloneNonIdentifiable : PhiAloneNonIdentifiable := by
  refine ⟨equalYieldWitness, equalYieldDoubleWitness, ?_, ?_⟩
  · norm_num [quantumYield, equalYieldWitness, equalYieldDoubleWitness]
  · norm_num [lifetime, equalYieldWitness, equalYieldDoubleWitness]

example : solutionWitness.kr = 1.0e8 := rfl

example : equalYieldWitness.kr = 1 := rfl

end CompChemGenealogy.Theories.RACI
