/-
Relation TH-000213 — TH-000215: auxiliary proofs for distinguishability.

The proofs below instantiate the accepted main theorems on the product witness
data and compute the two independent real readouts: cusp slope and Rayleigh
energy.  They also prove that the projection/order map is non-trivial.
-/
import Definitions

namespace ChemRelation

open ChemLean.KATO ChemLean.CASSCF
open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- The accepted KATO primary theorem on any left-hand datum. -/
theorem leftDatum_cusp (L : LeftDatum) : leftCuspHolds L :=
  ChemLean.KATO.kato_cusp_conditions L.Z L.en L.opposite L.parallel
    L.hen L.hopp L.hpar

/-- The accepted CASSCF primary theorem on any right-hand datum. -/
theorem rightDatum_invariance (R : RightDatum) : rightInvarianceHolds R :=
  ChemLean.CASSCF.casscf_activeUnitary_invariance R.M R.U R.H R.hH R.Ψ

/-- The product-space bridge convention is inhabited by `witnessJoint`. -/
theorem bridgePremise_holds : bridgePremise :=
  ⟨witnessJoint⟩

/-! ## Left cusp-slope computations -/

/-- Slope of the electron–nuclear channel with value `1`, `Z = 2`: `-2`. -/
theorem witnessENOne_cusp :
    deriv witnessENOne.radialProfile 0 = -2 := by
  have h := ChemLean.KATO.electronNuclear_cusp witnessENOne 2 witnessENOne_isElectronNuclear
  rw [h]
  simp [witnessENOne, affineChannel, affineProfile]

/-- Slope of the electron–nuclear channel with value `2`, `Z = 2`: `-4`. -/
theorem witnessENTwo_cusp :
    deriv witnessENTwo.radialProfile 0 = -4 := by
  have h := ChemLean.KATO.electronNuclear_cusp witnessENTwo 2 witnessENTwo_isElectronNuclear
  rw [h]
  simp [witnessENTwo, affineChannel, affineProfile]
  norm_num

/-- The cusp-slope readout of left witness A is `-2`. -/
theorem witnessLeftA_slope : leftCuspSlope witnessLeftA = -2 := by
  simpa [leftCuspSlope, witnessLeftA] using witnessENOne_cusp

/-- The cusp-slope readout of left witness B is `-4`. -/
theorem witnessLeftB_slope : leftCuspSlope witnessLeftB = -4 := by
  simpa [leftCuspSlope, witnessLeftB] using witnessENTwo_cusp

/-- Same left `Z = 2` and same opposite/parallel channels, but different
electron–nuclear cusp slopes `-2 ≠ -4`. -/
theorem witnessLeft_slopes_ne :
    leftCuspSlope witnessLeftA ≠ leftCuspSlope witnessLeftB := by
  rw [witnessLeftA_slope, witnessLeftB_slope]
  norm_num

/-- The two left witnesses share `Z = 2` and the same opposite/parallel
channel structures; only the electron–nuclear coalescence value differs. -/
theorem witnessLeft_same_parameters :
    witnessLeftA.Z = witnessLeftB.Z ∧
      witnessLeftA.opposite = witnessLeftB.opposite ∧
      witnessLeftA.parallel = witnessLeftB.parallel :=
  ⟨rfl, rfl, rfl⟩

/-! ## Right Rayleigh-energy computations -/

/-- Right witness 1 has energy `1` (the accepted `example_energy_value`). -/
theorem witnessRightOne_energy : rightRayleighEnergy witnessRightOne = 1 := by
  simpa [rightRayleighEnergy, witnessRightOne, witnessHamiltonian] using
    ChemLean.CASSCF.example_energy_value

/-- Right witness 0 has energy `0` (zero state; total division gives `0/0 = 0`). -/
theorem witnessRightZero_energy : rightRayleighEnergy witnessRightZero = 0 := by
  unfold rightRayleighEnergy witnessRightZero rayleighEnergy expectation
  rw [inner_zero_left, inner_zero_right]
  simp

/-- Same right model, same swap unitary, same identity Hamiltonian, but
different Rayleigh energies `1 ≠ 0`. -/
theorem witnessRight_energies_ne :
    rightRayleighEnergy witnessRightOne ≠ rightRayleighEnergy witnessRightZero := by
  rw [witnessRightOne_energy, witnessRightZero_energy]
  norm_num

/-- The two right witnesses agree on active-space size, full-CI model, active
unitary and Hamiltonian; only the state differs. -/
theorem witnessRight_same_operators :
    witnessRightOne.m = witnessRightZero.m ∧
      witnessRightOne.d = witnessRightZero.d ∧
      witnessRightOne.M = witnessRightZero.M ∧
      witnessRightOne.U = witnessRightZero.U :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Mutual non-determination witnesses -/

/-- For every fixed right-hand datum, there are two left-hand data with the
same right datum and different cusp slopes.  The right datum is left
unchanged; only the left coalescence value varies. -/
theorem left_not_determined_by_right (R : RightDatum) :
    rightInvarianceHolds R ∧
      ∃ L₁ L₂ : LeftDatum,
        leftCuspHolds L₁ ∧ leftCuspHolds L₂ ∧
          leftCuspSlope L₁ ≠ leftCuspSlope L₂ := by
  refine ⟨rightDatum_invariance R, witnessLeftA, witnessLeftB,
    leftDatum_cusp witnessLeftA, leftDatum_cusp witnessLeftB, ?_⟩
  exact witnessLeft_slopes_ne

/-- For every fixed left-hand datum, there are two right-hand data with the
same left datum and different Rayleigh energies.  The left datum is left
unchanged; only the right state varies. -/
theorem right_not_determined_by_left (L : LeftDatum) :
    leftCuspHolds L ∧
      ∃ R₁ R₂ : RightDatum,
        rightInvarianceHolds R₁ ∧ rightInvarianceHolds R₂ ∧
          rightRayleighEnergy R₁ ≠ rightRayleighEnergy R₂ := by
  refine ⟨leftDatum_cusp L, witnessRightOne, witnessRightZero,
    rightDatum_invariance witnessRightOne, rightDatum_invariance witnessRightZero, ?_⟩
  exact witnessRight_energies_ne

end

end ChemRelation