import Definitions
import Proofs

/-!
# Relation statements: TRK sum rule vs Fano lineshape

Machine-checked statement of the candidate-space analysis. The two accepted
formalizations share no formalized observable: the left interface works with
finite sums of transition oscillator strengths, the right interface with a
continuum-normalized rational lineshape. The only dischargeable bridge is a
coordinate convention; candidate value identifications are refuted by explicit
interface facts. No substantive implication/equivalence/composition is
established (`ChemRelation.Result` bundles the interface-level evidence).
-/

namespace ChemRelation

open Filter Topology

/-- Non-empty concrete witness on the left interface: the two-level system with
`mₑ = 1`, `ℏ² = 8`, `E = (0,1)`, `x 0 1 = 2` saturates the TRK sum rule. -/
theorem trk_witness : TRK.trkSum 1 8 witnessE witnessX 0 = 1 := trk_witness_sum

/-- Non-empty concrete witness on the right interface: the Fano profile with
`D = 1`, `q = 2` has finite maximum `5` at `ε = 1/2`. -/
theorem fano_witness : FANO.profile 1 2 (1 / 2) = 5 := fano_witness_max

/-- Compatibility boundary: the only compatible interface-level bridge is the
coordinate convention `reducedEnergy (2ℏ) E_n E = (E - E_n)/ℏ`. -/
theorem boundary_energy_coordinate : bridgePremise_energyCoordinate 1 0 1 :=
  energyCoordinate_witness

/-- Exclusion point: sign obstruction refutes any direct value identification of
oscillator strengths with Fano profile values. -/
theorem exclusion_value_identification : ¬ bridgePremise_valueIdentification :=
  excluded_valueIdentification

/-- Exclusion point: the TRK saturation value `1` is not attained by the
unit-scale symmetric Fano profile at any finite reduced energy. -/
theorem exclusion_saturation_value : ¬ bridgePremise_saturationValue :=
  excluded_saturationValue

/-- Main relation-level declaration. It bundles: (i) non-vacuous witnesses from
both interfaces (`TRK.Card.card_trk_sum_rule`, `FANO.profile_at_inv`), (ii) the
asymptotic only coincidence `F_0(ε) → 1` at `ε → +∞`, (iii) non-attainment of
`1` at finite `ε`, (iv) exclusion of direct value identification, and (v) the
coordinate-convention bridge. It supports the `not_established` verdict for a
substantive relation within the declared candidate space. -/
theorem Result :
    TRK.trkSum 1 8 witnessE witnessX 0 = 1 ∧
    FANO.profile 1 2 (1 / 2) = 5 ∧
    Filter.Tendsto (fun ε : ℝ => FANO.profile 1 0 ε) Filter.atTop (nhds (1 : ℝ)) ∧
    (∀ ε : ℝ, FANO.profile 1 0 ε ≠ 1) ∧
    ¬ bridgePremise_valueIdentification ∧
    ¬ bridgePremise_saturationValue ∧
    bridgePremise_energyCoordinate 1 0 1 := by
  refine ⟨trk_witness, fano_witness, ?_, ?_, exclusion_value_identification,
    exclusion_saturation_value, boundary_energy_coordinate⟩
  · simpa using FANO.profile_tendsto_atTop 1 0
  · exact fun ε => profile_one_zero_ne_one ε

end ChemRelation
