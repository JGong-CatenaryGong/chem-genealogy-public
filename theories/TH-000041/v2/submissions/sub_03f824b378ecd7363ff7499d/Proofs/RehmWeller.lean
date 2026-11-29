import Statements

namespace ChemLean.Theories.RehmWeller

theorem rehmWellerEquation : GibbsFreeEnergyStatement := by
  intro pair
  rfl

theorem donorAcceptorPair_nonempty : Nonempty DonorAcceptorPair := by
  exact ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

theorem donorAcceptorPair_nontrivial :
    ∃ first second : DonorAcceptorPair, first ≠ second := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ?_⟩
  intro equality
  have oxidationEquality := congrArg DonorAcceptorPair.oxidationPotential equality
  norm_num at oxidationEquality

theorem gibbsFreeEnergy_nontrivial :
    ∃ first second : DonorAcceptorPair,
      photoinducedElectronTransferGibbsFreeEnergy first ≠
        photoinducedElectronTransferGibbsFreeEnergy second := by
  refine ⟨⟨0, 0, 0, 0, 1, 1, 1⟩, ⟨1, 0, 0, 0, 1, 1, 1⟩, ?_⟩
  norm_num [photoinducedElectronTransferGibbsFreeEnergy, coulombicWork]

end ChemLean.Theories.RehmWeller
