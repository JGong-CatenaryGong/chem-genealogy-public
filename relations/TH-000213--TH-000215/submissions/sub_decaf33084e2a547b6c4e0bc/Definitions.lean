/-
Relation TH-000213 (KATO) — TH-000215 (CASSCF): definitions and witness data.

The candidate space is deliberately a product of the two accepted interfaces:
left channel triples `(CoulombRadialChannel, …)` and right finite-dimensional
CASSCF/full-CI data `(FullCIModel, ActiveUnitary, CIOperator, state)`.  No
radial wavefunction is identified with a configuration-space vector, and no
cusp derivative is identified with a Rayleigh energy.  The only "bridge"
recorded here is this product-space alignment convention, together with explicit
witness data used to show that the two real-valued readouts vary independently.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.KATO ChemLean.CASSCF
open Matrix WithLp
open scoped ComplexInnerProductSpace

noncomputable section

/-- A left-hand KATO instance: the three radial channels and parameter
identifications appearing in `ChemLean.KATO.kato_cusp_conditions`. -/
structure LeftDatum where
  Z : ℝ
  en : CoulombRadialChannel
  opposite : CoulombRadialChannel
  parallel : CoulombRadialChannel
  hen : IsElectronNuclear en Z
  hopp : IsOppositeSpin opposite
  hpar : IsParallelSpin parallel

/-- A right-hand CASSCF instance: a full-CI model, an active-orbital unitary,
a self-adjoint Hamiltonian and a configuration-space state. -/
structure RightDatum where
  m : ℕ
  d : ℕ
  M : FullCIModel m d
  U : ActiveUnitary m
  H : CIOperator d
  hH : IsSelfAdjoint H
  Ψ : CIState d

/-- Joint candidate data: a left channel triple and right CASSCF data without
any cross-domain identification. -/
structure JointDatum where
  left : LeftDatum
  right : RightDatum

/-- Product-space bridge convention: the joint candidate space is inhabited.
This is a definitional compatibility convention, not a physical bridge premise. -/
def bridgePremise : Prop := Nonempty JointDatum

/-- The left real-valued readout used for distinguishability: the
electron–nuclear projected radial derivative at coalescence. -/
def leftCuspSlope (L : LeftDatum) : ℝ := deriv L.en.radialProfile 0

/-- The right real-valued readout used for distinguishability: the
Rayleigh-quotient CASSCF energy of the chosen Hamiltonian and state. -/
def rightRayleighEnergy (R : RightDatum) : ℝ := rayleighEnergy R.H R.Ψ

/-- The exact conclusion of the accepted left primary theorem for a datum. -/
def leftCuspHolds (L : LeftDatum) : Prop :=
  deriv L.en.radialProfile 0 = -L.Z * L.en.radialProfile 0 ∧
    deriv L.opposite.radialProfile 0 =
      (1 / 2 : ℝ) * L.opposite.radialProfile 0 ∧
    deriv L.parallel.radialProfile 0 =
      (1 / 4 : ℝ) * L.parallel.radialProfile 0

/-- The exact conclusion of the accepted right primary theorem for a datum. -/
def rightInvarianceHolds (R : RightDatum) : Prop :=
  (rayleighEnergy (R.M.covariant R.U R.H) (R.M.act R.U R.Ψ) =
      rayleighEnergy R.H R.Ψ) ∧
    (∀ A : CIOperator R.d,
      expectation (R.M.covariant R.U A) (R.M.act R.U R.Ψ) =
        expectation A R.Ψ) ∧
    (inner ℂ (R.M.act R.U R.Ψ) (R.M.act R.U R.Ψ) = inner ℂ R.Ψ R.Ψ) ∧
    Function.Bijective (R.M.act R.U) ∧
    IsSelfAdjoint (R.M.covariant R.U R.H)

/-! ## Concrete witnesses -/

/-- Electron–nuclear channel with `Z = 2`, coalescence value `1`, and slope `-2`. -/
def witnessENOne : CoulombRadialChannel :=
  affineChannel 0 1 (-2) 1 (by norm_num)

/-- Electron–nuclear channel with the same `Z = 2` but coalescence value `2`
and slope `-4`. -/
def witnessENTwo : CoulombRadialChannel :=
  affineChannel 0 1 (-2) 2 (by norm_num)

/-- Opposite-spin witness channel, value `2` and slope `1`. -/
def witnessOpposite : CoulombRadialChannel :=
  affineChannel 0 (1 / 2 : ℝ) 1 2 (by norm_num)

/-- Parallel-spin rank-one witness channel, value `4` and slope `1`. -/
def witnessParallel : CoulombRadialChannel :=
  affineChannel 1 (1 / 2 : ℝ) 1 4 (by norm_num)

theorem witnessENOne_isElectronNuclear :
    IsElectronNuclear witnessENOne 2 :=
  ⟨rfl, rfl, rfl⟩

theorem witnessENTwo_isElectronNuclear :
    IsElectronNuclear witnessENTwo 2 :=
  ⟨rfl, rfl, rfl⟩

theorem witnessOpposite_isOppositeSpin :
    IsOppositeSpin witnessOpposite :=
  ⟨rfl, rfl, rfl⟩

theorem witnessParallel_isParallelSpin :
    IsParallelSpin witnessParallel :=
  ⟨rfl, rfl, rfl⟩

/-- Left datum A: value `1` in the electron–nuclear channel, slope `-2`. -/
def witnessLeftA : LeftDatum where
  Z := 2
  en := witnessENOne
  opposite := witnessOpposite
  parallel := witnessParallel
  hen := witnessENOne_isElectronNuclear
  hopp := witnessOpposite_isOppositeSpin
  hpar := witnessParallel_isParallelSpin

/-- Left datum B: identical `Z = 2` and spin channels, but value `2` in the
electron–nuclear channel, slope `-4`. -/
def witnessLeftB : LeftDatum where
  Z := 2
  en := witnessENTwo
  opposite := witnessOpposite
  parallel := witnessParallel
  hen := witnessENTwo_isElectronNuclear
  hopp := witnessOpposite_isOppositeSpin
  hpar := witnessParallel_isParallelSpin

/-- The identity Hamiltonian on the two-dimensional full-CI space. -/
def witnessHamiltonian : CIOperator 2 :=
  ContinuousLinearMap.id ℂ (CIState 2)

theorem witnessHamiltonian_isSelfAdjoint :
    IsSelfAdjoint witnessHamiltonian :=
  ChemLean.CASSCF.identity_isSelfAdjoint

/-- Right witness 1: `idModel 2`, swap unitary, identity Hamiltonian, state `e₀`. -/
def witnessRightOne : RightDatum where
  m := 2
  d := 2
  M := ChemLean.CASSCF.exampleModel
  U := swapUnitary
  H := witnessHamiltonian
  hH := witnessHamiltonian_isSelfAdjoint
  Ψ := ChemLean.CASSCF.examplePsi

/-- Right witness 0: same model, unitary and Hamiltonian, zero state. -/
def witnessRightZero : RightDatum where
  m := 2
  d := 2
  M := ChemLean.CASSCF.exampleModel
  U := swapUnitary
  H := witnessHamiltonian
  hH := witnessHamiltonian_isSelfAdjoint
  Ψ := 0

/-- Joint witness with left datum A and right witness 1. -/
def witnessJoint : JointDatum where
  left := witnessLeftA
  right := witnessRightOne

end

end ChemRelation