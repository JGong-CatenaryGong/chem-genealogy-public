import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace ChemLean.Theories.RehmWeller

structure DonorAcceptorPair where
  oxidationPotential : ℝ
  reductionPotential : ℝ
  excitationEnergy : ℝ
  elementaryCharge : ℝ
  vacuumPermittivity : ℝ
  solventPermittivity : ℝ
  separationDistance : ℝ

noncomputable def coulombicWork (pair : DonorAcceptorPair) : ℝ :=
  pair.elementaryCharge ^ 2 /
    (4 * Real.pi * pair.vacuumPermittivity * pair.solventPermittivity *
      pair.separationDistance)

noncomputable def photoinducedElectronTransferGibbsFreeEnergy
    (pair : DonorAcceptorPair) : ℝ :=
  pair.oxidationPotential - pair.reductionPotential - pair.excitationEnergy -
    coulombicWork pair

end ChemLean.Theories.RehmWeller
