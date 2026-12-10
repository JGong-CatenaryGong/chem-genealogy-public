/-
  ChemRelation — bridge definitions for TH-000027 (FluorPhos) and TH-000105 (FANO).

  The only exact link explored here is algebraic: the continuum-normalized Fano
  profile is the left theory's phosphorescence/fluorescence yield ratio, multiplied
  by D², for a two-state level scheme whose rate ratios are read off from the Fano
  parameters.  The rate assignment is a mathematical decoding, not a physical
  identification: q and ε are not rate constants.

  This file defines the decoded level scheme and the explicit bridge record.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open FluorPhos

/-- The two-state level scheme decoded from the Fano parameters `q` and `ε`:
`k_F = 1`, `k_ISC = (q+ε)²`, `k_IC = 0`, `k_P = 1`, `k_NR = ε²`.

With this assignment the left yield ratio is
`(k_ISC/k_F) * (k_P/(k_P+k_NR)) = (q+ε)²/(1+ε²)`, exactly the normalized
Fano profile. -/
noncomputable def fanoRates (q ε : ℝ) : FluorPhos.LevelScheme where
  kF := 1
  kISC := (q + ε) ^ 2
  kIC := 0
  kP := 1
  kNR := ε ^ 2
  kF_nonneg := by norm_num
  kISC_nonneg := by positivity
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by positivity
  kF_pos := by norm_num
  s1Total_pos := by positivity
  t1Total_pos := by positivity

/-- Bridge B1: the algebraic decoding of the Fano parameters into the left
rate ratios.  These are equalities in the decoded scheme, not a physical claim
that `q` or `ε` is a rate constant. -/
structure FanoRateBridge (q ε : ℝ) : Prop where
  /-- The fluorescence rate is normalized to one. -/
  kF_eq : (fanoRates q ε).kF = 1
  /-- The intersystem-crossing rate is the squared Fano numerator shift. -/
  kISC_eq : (fanoRates q ε).kISC = (q + ε) ^ 2
  /-- Internal conversion is switched off in the decoding. -/
  kIC_eq : (fanoRates q ε).kIC = 0
  /-- The phosphorescence rate is normalized to one. -/
  kP_eq : (fanoRates q ε).kP = 1
  /-- The triplet nonradiative rate is the squared reduced energy. -/
  kNR_eq : (fanoRates q ε).kNR = ε ^ 2

/-- Every pair `(q, ε)` admits the bridge record. -/
theorem bridgePremise (q ε : ℝ) : FanoRateBridge q ε :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end ChemRelation
