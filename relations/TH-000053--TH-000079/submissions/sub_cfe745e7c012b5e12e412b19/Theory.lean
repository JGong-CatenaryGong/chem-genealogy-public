/-
  Entry module for the relation between TH-000053 (Hartree–Fock
  Self-Consistent-Field Theory, version 3) and TH-000079 (Hückel Chain and Ring
  Spectra, version 3).

  The proved relation is a conditional composition under the explicit
  zero-mean-field bridge B1 (`ChemRelation.ChainHFBridge`): the Hückel
  one-electron chain operator is identified with the HF one-electron part `h`
  with vanishing Coulomb and exchange operators `J = K = 0`.  Under this bridge
  the right-hand chain eigenpair theorem `HMOSPEC.chain_hasEigenvector` yields
  left Fock eigen-equations and self-consistent occupied orbitals, and the
  finite chain spectrum yields a Rayleigh variational instance with zero
  correlation energy.  Concrete nonempty witnesses are
  `ChemRelation.witnessBridge` and `ChemRelation.witness_concrete`.

  This is not model or result equivalence: the ring sector, nonzero mean-field
  HF physics, and general positive correlation energy are outside the proved
  bridge and are recorded as exclusions in `report.json`.
-/
import Definitions
import Proofs
import Statements
