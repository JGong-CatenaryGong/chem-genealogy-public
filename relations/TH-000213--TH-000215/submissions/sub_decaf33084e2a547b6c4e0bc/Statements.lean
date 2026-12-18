/-
Relation TH-000213 (KATO) — TH-000215 (CASSCF): main statement.

`ChemRelation.Result` records the strictly proved relation in the product
candidate space: the accepted KATO cusp theorem and the accepted CASSCF
unitary-invariance theorem both hold on their respective data, and their two
real readouts are mutually non-determining (distinguishable).  Fixing the right
CASSCF datum allows two left cusp slopes `-2` and `-4`; fixing the left datum
allows two right Rayleigh energies `1` and `0`.  Hence neither side alone
determines the other's central readout; no model/result equivalence, implication
or conditional composition is asserted.
-/
import Proofs

namespace ChemRelation

open ChemLean.KATO ChemLean.CASSCF
open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- **Main relation result: mutual distinguishability / non-determination in
the product candidate space of TH-000213 and TH-000215.**

1. For every left datum, the accepted KATO primary theorem yields the three
   cusp relations (`leftCuspHolds`).
2. For every right datum, the accepted CASSCF primary theorem yields energy
   invariance, observable equivariance, norm preservation, bijectivity and
   self-adjointness (`rightInvarianceHolds`).
3. For every fixed right datum, two left data exist (same `Z = 2`, same
   opposite/parallel channels) with cusp slopes `-2` and `-4`, so the right
   CASSCF datum does not determine the KATO readout.
4. For every fixed left datum, two right data exist (same model, unitary and
   Hamiltonian; states `e₀` and `0`) with Rayleigh energies `1` and `0`, so
   the left KATO datum does not determine the CASSCF readout. -/
theorem Result :
    bridgePremise ∧
    (∀ L : LeftDatum, leftCuspHolds L) ∧
    (∀ R : RightDatum, rightInvarianceHolds R) ∧
    (∀ R : RightDatum,
      rightInvarianceHolds R ∧
        ∃ L₁ L₂ : LeftDatum,
          leftCuspHolds L₁ ∧ leftCuspHolds L₂ ∧
            leftCuspSlope L₁ ≠ leftCuspSlope L₂) ∧
    (∀ L : LeftDatum,
      leftCuspHolds L ∧
        ∃ R₁ R₂ : RightDatum,
          rightInvarianceHolds R₁ ∧ rightInvarianceHolds R₂ ∧
            rightRayleighEnergy R₁ ≠ rightRayleighEnergy R₂) := by
  refine ⟨bridgePremise_holds, leftDatum_cusp, rightDatum_invariance, ?_, ?_⟩
  · intro R
    exact left_not_determined_by_right R
  · intro L
    exact right_not_determined_by_left L

/-- **Compatibility boundary / exclusion point.** The two central readouts are
not inversely identifiable from the other side's data: the two left witnesses
share `Z` and the spin channels but have different cusp slopes, while the two
right witnesses share the full-CI model, unitary and Hamiltonian but have
different Rayleigh energies. -/
theorem boundary_exclusion_point :
    witnessLeftA.Z = witnessLeftB.Z ∧
      witnessLeftA.opposite = witnessLeftB.opposite ∧
      witnessLeftA.parallel = witnessLeftB.parallel ∧
      leftCuspSlope witnessLeftA ≠ leftCuspSlope witnessLeftB ∧
      witnessRightOne.m = witnessRightZero.m ∧
      witnessRightOne.d = witnessRightZero.d ∧
      witnessRightOne.M = witnessRightZero.M ∧
      witnessRightOne.U = witnessRightZero.U ∧
      rightRayleighEnergy witnessRightOne ≠ rightRayleighEnergy witnessRightZero := by
  obtain ⟨hZL, hOL, hPL⟩ := witnessLeft_same_parameters
  obtain ⟨hmR, hdR, hMR, hUR⟩ := witnessRight_same_operators
  exact ⟨hZL, hOL, hPL, witnessLeft_slopes_ne,
    hmR, hdR, hMR, hUR, witnessRight_energies_ne⟩

/-- **Non-empty concrete witness bundle.** The product space is inhabited, both
accepted primary theorems hold on their witnesses, and the readouts take the
explicit independent values `-2`, `-4` and `1`, `0`. -/
theorem witness_concrete :
    bridgePremise ∧
      leftCuspHolds witnessLeftA ∧ leftCuspHolds witnessLeftB ∧
      rightInvarianceHolds witnessRightOne ∧ rightInvarianceHolds witnessRightZero ∧
      leftCuspSlope witnessLeftA = -2 ∧ leftCuspSlope witnessLeftB = -4 ∧
      rightRayleighEnergy witnessRightOne = 1 ∧ rightRayleighEnergy witnessRightZero = 0 ∧
      leftCuspSlope witnessLeftA ≠ leftCuspSlope witnessLeftB ∧
      rightRayleighEnergy witnessRightOne ≠ rightRayleighEnergy witnessRightZero := by
  refine ⟨bridgePremise_holds, leftDatum_cusp witnessLeftA, leftDatum_cusp witnessLeftB,
    rightDatum_invariance witnessRightOne, rightDatum_invariance witnessRightZero,
    witnessLeftA_slope, witnessLeftB_slope, witnessRightOne_energy,
    witnessRightZero_energy, witnessLeft_slopes_ne, witnessRight_energies_ne⟩

end

end ChemRelation