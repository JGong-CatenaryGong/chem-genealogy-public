/-
  Entry module for the relation between TH-000028 (Förster Resonance Energy
  Transfer, version 3) and TH-000090 (Fermi Golden Rule for Photon Absorption,
  version 3).

  The proved relation is a conditional composition: bridge B1
  (`ChemRelation.TransferBridge`) is retained as an explicit hypothesis; under
  it the FGR continuum rate with dipole–dipole coupling scaling
  `V(Ef) = g (R₀/R)^3` and prefactor matching `(2π/ℏ)g²ρ(Ef) = k_D` equals the
  Förster weak-coupling transfer rate, and `Forster.rateEfficiency` agrees
  pointwise with the closed-form Förster efficiency.  Nonempty concrete
  witnesses are `ChemRelation.witnessBridgeR2` and
  `ChemRelation.witnessBridgeR0`.
-/
import Definitions
import Proofs
import Statements
