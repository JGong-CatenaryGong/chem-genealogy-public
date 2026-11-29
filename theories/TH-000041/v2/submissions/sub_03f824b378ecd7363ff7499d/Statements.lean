import Definitions

namespace ChemLean.Theories.RehmWeller

def GibbsFreeEnergyStatement : Prop :=
  ∀ pair : DonorAcceptorPair,
    photoinducedElectronTransferGibbsFreeEnergy pair =
      pair.oxidationPotential - pair.reductionPotential - pair.excitationEnergy -
        pair.elementaryCharge ^ 2 /
          (4 * Real.pi * pair.vacuumPermittivity * pair.solventPermittivity *
            pair.separationDistance)

end ChemLean.Theories.RehmWeller
