import Definitions

/-!
# Relation proofs: TRK sum rule vs Fano lineshape

Interface-level lemmas: the coordinate convention, concrete non-vacuity witnesses
from both accepted interfaces, and exclusion of the two candidate value
identifications.
-/

namespace ChemRelation

/-- Bridge B1 is discharged as a coordinate convention: with `Γ = 2ℏ` and
`E_r = E_n`, `reducedEnergy` agrees with `(E - E_n)/ℏ` for `ℏ ≠ 0`. -/
theorem bridge_energyCoordinate_eq_frequency (hbar E_n E : ℝ) (hh : hbar ≠ 0) :
    bridgePremise_energyCoordinate hbar E_n E := by
  unfold bridgePremise_energyCoordinate FANO.reducedEnergy
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hh, h2]

/-- The concrete two-level witness satisfies the left interface's canonical
double-commutator hypothesis. -/
theorem witness_canonical : TRK.CanonicalCommutator 1 8 witnessE witnessX 0 := by
  unfold TRK.CanonicalCommutator TRK.doubleCommutatorDiag TRK.dipoleWeight
  simp [witnessE, witnessX, Fin.sum_univ_two]
  norm_num

/-- Left non-vacuity witness through the public card theorem
`TRK.Card.card_trk_sum_rule`: total oscillator strength equals one. -/
theorem trk_witness_sum : TRK.trkSum 1 8 witnessE witnessX 0 = 1 :=
  TRK.Card.card_trk_sum_rule (me := 1) (hbarSq := 8) (E := witnessE) (x := witnessX) (n := 0)
    (by norm_num) (by norm_num) witness_canonical

/-- Right non-vacuity witness through the public theorem `FANO.profile_at_inv`:
the finite maximum of the profile with `D = 1`, `q = 2` is attained at `ε = 1/2`. -/
theorem fano_witness_max : FANO.profile 1 2 (1 / 2) = 5 := by
  have h := FANO.profile_at_inv 1 2 (by norm_num : (2 : ℝ) ≠ 0)
  rw [h]
  norm_num

/-- The downward transition of the two-level witness has oscillator strength
`-1`. -/
theorem oscillatorStrength_neg_witness :
    TRK.oscillatorStrength 1 8 witnessE witnessX 0 1 = -1 := by
  unfold TRK.oscillatorStrength
  norm_num [witnessE, witnessX]

/-- Every Fano profile value is nonnegative. -/
theorem profile_witness_nonneg (D q ε : ℝ) : 0 ≤ FANO.profile D q ε :=
  FANO.profile_nonneg D q ε

/-- Bridge B2 is excluded: the TRK oscillator strength can be negative (`-1` on
the downward witness transition), whereas every Fano profile value is
nonnegative, so no Fano parameter tuple matches it. -/
theorem excluded_valueIdentification : ¬ bridgePremise_valueIdentification := by
  intro h
  obtain ⟨D, q, ε, hEq⟩ := h 1 8 witnessE witnessX 0 1
  rw [oscillatorStrength_neg_witness] at hEq
  have hnonneg := FANO.profile_nonneg D q ε
  linarith

/-- For `D = 1`, `q = 0`, the profile is `ε^2/(1+ε^2)`, which never equals `1`
at any finite reduced energy `ε`. -/
theorem profile_one_zero_ne_one (ε : ℝ) : FANO.profile 1 0 ε ≠ 1 := by
  intro h
  have hq : FANO.profile 1 0 ε = ε ^ 2 / (1 + ε ^ 2) := by
    simpa using FANO.profile_q_zero 1 ε
  rw [hq, div_eq_iff (ne_of_gt (FANO.one_add_sq_pos ε))] at h
  linarith

/-- Bridge B3 is excluded: the unit-scale symmetric (`q = 0`) Fano profile never
attains the TRK saturation value `1` at finite `ε`; it only approaches it
asymptotically (`FANO.profile_tendsto_atTop`). -/
theorem excluded_saturationValue : ¬ bridgePremise_saturationValue := by
  intro h
  obtain ⟨ε, hε⟩ := h
  exact profile_one_zero_ne_one ε hε

/-- Concrete instance of the coordinate convention bridge. -/
theorem energyCoordinate_witness : bridgePremise_energyCoordinate 1 0 1 :=
  bridge_energyCoordinate_eq_frequency 1 0 1 (by norm_num)

end ChemRelation
