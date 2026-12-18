import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Hartree–Fock SCF (TH-000053) vs harmonic oscillator (TH-000158)

The bridge builds a concrete single-occupied-orbital Hartree–Fock model whose
one-electron operator is the harmonic-oscillator Hamiltonian in its number-basis
representation and whose Coulomb/exchange mean field is zero. The HOE number
basis then supplies explicit Fock eigen-orbitals and an exact eigenvalue
classification for this model.
-/

noncomputable section

namespace ChemRelation

open HFSCF HOE

/-- The harmonic-oscillator Hamiltonian, regarded as a real-linear endomorphism
of the complex coefficient state space `ℕ → ℂ` (restriction of scalars). -/
noncomputable def hoeHamiltonianLin (c : ℝ) : HOE.State →ₗ[ℝ] HOE.State where
  toFun := HOE.hamiltonian c
  map_add' := by
    intro f g
    funext n
    simp [HOE.hamiltonian, mul_add]
  map_smul' := by
    intro r f
    funext n
    simp [HOE.hamiltonian, mul_assoc, mul_left_comm, mul_comm]

/-- The bridge HF model: one occupied orbital, `occ = {()}`, no Coulomb or
exchange mean field (`J = K = 0`), one-electron operator equal to the HOE
Hamiltonian, and occupied orbital the number-basis vector `basis v`. -/
def hoeHFModelAt (c : ℝ) (v : ℕ) : HFSCF.HFModel HOE.State Unit where
  h := hoeHamiltonianLin c
  J := fun _ => 0
  K := fun _ => 0
  occ := {()}
  orbital := fun _ => HOE.basis v
  detEnergy := fun _ => 0

end ChemRelation
