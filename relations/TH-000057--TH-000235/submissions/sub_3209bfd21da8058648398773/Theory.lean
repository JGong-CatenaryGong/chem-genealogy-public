import Proofs.LeftInterface
import Proofs.RightInterface
import Definitions
import Proofs
import Statements

/-!
# Koopmans' theorem × conical-intersection seam accessibility (TH-000057 × TH-000235)

Relation exploration between

* `TH-000057` (left) — Koopmans' theorem in the frozen-orbital Hartree–Fock
  model: `Koopmans.koopmans_ionization` proves
  `E⁺_frozen - E_HF = - ε_k` for an occupied spin-orbital `k`, together with
  the electron-affinity version (`Koopmans.koopmans_affinity`) and the exact
  decomposition of the Koopmans error into orbital-relaxation and correlation
  corrections (`Koopmans.exactIonizationEnergy_eq`);
* `TH-000235` (right) — conical-intersection seam accessibility in a compact
  confined domain: `CISEAM.seam_eq_zeroSet` identifies the seam with the zero
  set of the two-level adiabatic gap, and
  `CISEAM.seam_accessibility_dichotomy` gives, for every compact `D`, either a
  strictly positive uniform gap bound or an accessible zero-gap point in `D`.

Verdict: `not_established` / `mathematicalCoincidence`.  Within the declared
candidate space the two interfaces share no computed quantity: the left is a
finite-index algebraic identity between an ionization energy and a Fock
orbital energy, the right is a topological dichotomy for a two-level
adiabatic gap on a topological coordinate space.  The only provable
cross-interface claim is the energy-unit convention alignment
`ChemRelation.bridgePremise_energyUnitConvention`; the candidate value
identification `ChemRelation.bridgePremise_gapEqualsIonizationEnergy` is
refuted by `ChemRelation.not_gapEqualsIonizationEnergy`; the physical bridge
linking frozen-orbital integral data to a nuclear-coordinate-dependent
two-state Hamiltonian is not formalized on either side and remains `open`.

Primary declaration: `ChemRelation.Result`.
-/
