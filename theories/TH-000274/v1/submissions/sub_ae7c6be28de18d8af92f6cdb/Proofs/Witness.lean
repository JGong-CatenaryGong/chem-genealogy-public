import Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete witness and non-vacuity checks for TH-000274

The witness fixes simple positive kernel constants and
`V0 = V1bar = nu_e = T = 1`, `p = 1`, `φ = 1/8`, and chooses `χ` so that the
Flory–Rehner residual vanishes at that interior state.  The state is then shown
to satisfy the solvent-equilibrium derivative condition, so the hypotheses of
`FRSWELL.equilibrium_implies_frEquation` are nonempty.  A second check shows
that the residual depends nontrivially on `χ`, so the equilibrium equation is
not an identically satisfied definition.
-/

namespace FRSWELL

namespace Witness

noncomputable section

open Real

/-- Simple positive physical-constant record used only for the concrete
non-vacuity witness (not a claim about the numerical values of `NA` or `kB`). -/
def physConstants : ChemLean.Kernel.PhysicalConstants :=
  { R := 1, F := 1, kB := 1, NA := 1, eCharge := 1, h := 1, cLight := 1,
    R_pos := by norm_num, F_pos := by norm_num, kB_pos := by norm_num,
    NA_pos := by norm_num, eCharge_pos := by norm_num, h_pos := by norm_num,
    cLight_pos := by norm_num, R_eq := by norm_num, F_eq := by norm_num }

/-- One-parameter family of witness models with unit dry volume, unit solvent
molar volume, unit effective chain density, and unit temperature. -/
def baseModel (χ : ℝ) : Model where
  constants := physConstants
  V0 := 1
  V1bar := 1
  nu_e := 1
  chi := χ
  T := 1
  p := 1
  V0_pos := by norm_num
  V1bar_pos := by norm_num
  nu_e_pos := by norm_num
  T_pos := by norm_num

/-- Interior polymer volume fraction of the witness. -/
def phi : ℝ := 1 / 8

/-- Interaction parameter chosen so that the Flory–Rehner residual vanishes at
`φ = 1/8`. -/
def chiStar : ℝ :=
  -(Real.log (1 - phi) + phi + (phi ^ ((1 : ℝ) / 3) - phi / 2)) / phi ^ 2

/-- The concrete witness model. -/
def witnessModel : Model := baseModel chiStar

lemma phi_pos : 0 < phi := by norm_num [phi]

lemma phi_lt_one : phi < 1 := by norm_num [phi]

/-- The chosen interaction parameter makes the scalar residual vanish. -/
lemma residual_zero : frResidual witnessModel phi = 0 := by
  have hphi : phi ≠ 0 := by norm_num [phi]
  unfold frResidual witnessModel baseModel chiStar
  field_simp [hphi]
  ring

/-- The residual has a genuine dependence on `χ`: changing `χ` by `1` changes
the residual by `φ^2`. -/
lemma residual_chi_difference :
    frResidual (baseModel 1) phi - frResidual (baseModel 0) phi = phi ^ 2 := by
  unfold frResidual baseModel
  simp [phi]

/-- Consequently, two choices of `χ` give different residual values. -/
lemma residual_chi_ne : frResidual (baseModel 1) phi ≠ frResidual (baseModel 0) phi := by
  intro h
  have hd := residual_chi_difference
  rw [h, sub_self] at hd
  have hpos : 0 < phi ^ 2 := by nlinarith [phi_pos]
  linarith

/-- The concrete state is a solvent-equilibrium state (the derivative of the
free energy with respect to `N1` vanishes). -/
lemma equilibrium_witness :
    IsSolventEquilibrium witnessModel (solventMoleculeNumber witnessModel phi) := by
  have hn : 0 < solventMoleculeNumber witnessModel phi :=
    solventMoleculeNumber_pos witnessModel phi_pos phi_lt_one
  have hderiv := hasDerivAt_totalFreeEnergy_of_molecules witnessModel hn
  have hphi : phiOfMolecules witnessModel (solventMoleculeNumber witnessModel phi) = phi :=
    phiOfMolecules_solventMoleculeNumber witnessModel phi_pos
  rw [hphi, residual_zero] at hderiv
  simpa [IsSolventEquilibrium] using hderiv

/-- The main theorem applies to the witness; this is the theorem instance with
no vacuous hypothesis. -/
lemma main_theorem_instance :
    Real.log (1 - phi) + phi + witnessModel.chi * phi ^ 2 +
      witnessModel.nu_e * witnessModel.V1bar * (phi ^ ((1 : ℝ) / 3) - phi / 2) = 0 :=
  equilibrium_implies_frEquation witnessModel phi_pos phi_lt_one equilibrium_witness

end

end Witness

end FRSWELL
