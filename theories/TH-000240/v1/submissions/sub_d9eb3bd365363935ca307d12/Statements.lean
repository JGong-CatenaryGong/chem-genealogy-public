/-
  Main statements for TH-000240 (FRENKEL2): Two-Site Frenkel Exciton
  Bright and Dark State Selection.

  All results are stated for real parameters `E`, `J`, `kappa` and a
  three-component transition-dipole vector `mu : Dipole`. No additional
  assumptions beyond the pure two-site Frenkel model are introduced.
-/
import Proofs.Basic

noncomputable section

open scoped BigOperators

namespace FRENKEL2

/-- Orthonormality of the eigenstates `|+⟩` and `|-⟩`. -/
theorem eigenstates_orthonormal :
    (∑ i : Fin 2, psiPlus i * psiPlus i) = 1 ∧
    (∑ i : Fin 2, psiMinus i * psiMinus i) = 1 ∧
    (∑ i : Fin 2, psiPlus i * psiMinus i) = 0 :=
  psi_orthonormal

/-- The eigenstate equations `H |+⟩ = (E + J)|+⟩` and
    `H |-⟩ = (E - J)|-⟩` for `H = [[E, J], [J, E]]`. -/
theorem eigenstate_equations (E J : ℝ) : EigenstateEquations E J :=
  hamiltonian_eigenstates_proof E J

/-- Transition dipole of `|+⟩` equals `(μ_1 + μ_2)/√2`. -/
theorem transitionDipole_plus_formula (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiPlus = muPlus mu1 mu2 :=
  transitionDipole_psiPlus mu1 mu2

/-- Transition dipole of `|-⟩` equals `(μ_1 - μ_2)/√2`. -/
theorem transitionDipole_minus_formula (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiMinus = muMinus mu1 mu2 :=
  transitionDipole_psiMinus mu1 mu2

/-- Energy splitting between the two eigenstates, `E_+ - E_- = 2J`. -/
theorem energy_splitting (E J : ℝ) :
    plusEnergy E J - minusEnergy E J = 2 * J := by
  unfold plusEnergy minusEnergy
  ring

/-- Parallel-dipole selection rules: `|μ_+|^2 = 2|μ|^2` and `|μ_-|^2 = 0`. -/
theorem parallel_selection_rules (mu : Dipole) : ParallelSelection mu :=
  parallel_selection_aux mu

/-- Antiparallel-dipole selection rules: the `+` channel is dark and
    `|μ_-|^2 = 2|μ|^2`. -/
theorem antiparallel_selection_rules (mu : Dipole) : AntiparallelSelection mu :=
  antiparallel_selection_aux mu

/-- Parallel-dipole radiative rates: bright channel twice monomer, dark zero. -/
theorem parallel_radiative_rates (kappa : ℝ) (mu : Dipole) :
    ParallelRadiativeSelection kappa mu :=
  parallel_radiative_aux kappa mu

/-- Antiparallel-dipole radiative rates: `+` channel dark, `-` channel twice
    the monomer rate. -/
theorem antiparallel_radiative_rates (kappa : ℝ) (mu : Dipole) :
    AntiparallelRadiativeSelection kappa mu :=
  antiparallel_radiative_aux kappa mu

/-- The selection rules reverse between parallel and antiparallel dipoles. -/
theorem selection_rules_reverse (mu : Dipole) :
    ParallelSelection mu ∧ AntiparallelSelection mu :=
  ⟨parallel_selection_rules mu, antiparallel_selection_rules mu⟩

/-- The bright radiative channel is strictly positive when the proportionality
    constant and the monomer squared dipole are positive. -/
theorem bright_channel_rate_positive (kappa : ℝ) (mu : Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < dipoleNormSq mu) :
    0 < radiativeRate kappa (muPlus mu mu) :=
  bright_channel_rate_pos kappa mu hkappa hmu

/-- Parallel-dipole bright/dark selection packaged with the eigenstate
    energies. -/
theorem parallel_bright_dark_selection (E J : ℝ) (mu : Dipole) :
    EigenstateEquations E J ∧ ParallelSelection mu :=
  ⟨eigenstate_equations E J, parallel_selection_rules mu⟩

/-- Antiparallel-dipole bright/dark selection packaged with the eigenstate
    energies. -/
theorem antiparallel_bright_dark_selection (E J : ℝ) (mu : Dipole) :
    EigenstateEquations E J ∧ AntiparallelSelection mu :=
  ⟨eigenstate_equations E J, antiparallel_selection_rules mu⟩

/-- **Primary theorem.** Complete two-site Frenkel bright/dark selection
    statement: the eigenstates `|±⟩ = (|1⟩ ± |2⟩)/√2` obey
    `H |±⟩ = (E ± J)|±⟩`; for parallel dipoles the `+` state is bright with
    `|μ_+|^2 = 2|μ|^2` and the `-` state is dark; for antiparallel dipoles
    these rules reverse; and with `k_rad = κ|μ|^2` the bright channel has
    twice the monomer rate while the dark channel vanishes. -/
theorem bright_dark_selection (E J kappa : ℝ) (mu : Dipole) :
    FrenkelSelectionStatement E J kappa mu :=
  ⟨eigenstate_equations E J,
   parallel_selection_rules mu,
   antiparallel_selection_rules mu,
   parallel_radiative_rates kappa mu,
   antiparallel_radiative_rates kappa mu⟩

end FRENKEL2
