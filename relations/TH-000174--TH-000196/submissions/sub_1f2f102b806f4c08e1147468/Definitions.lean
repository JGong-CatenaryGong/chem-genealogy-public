import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Bridge definitions for the hydrogenic-spectrum / spin-one-half relation

This module defines the explicit interface bridge between the accepted
`TH-000174` hydrogenic-spectrum formalization (`HEN`) and the accepted
`TH-000196` spin-one-half formalization (`SPINHALF`).

The bridge has two components, both recorded as explicit definitions here:
* `hbarMapping` identifies the left reduced Planck constant parameter with the
  right kernel-derived `hbar C = C.h / (2 * pi)`.
* `spinMapping` identifies the left's hard-coded two spin orientations with
  the number of one-dimensional `S_z` eigenspaces derived on the right.

The left artifact has no spin operator and the right artifact has no orbital
Hamiltonian.  The bridge therefore does not identify any operator or space; it
only identifies the two numerical multiplicities that both artifacts use.
-/

namespace ChemRelation

/-- The number of spin states carried by the right spin-one-half
representation: the sum of the complex dimensions of the two `S_z`
eigenspaces, which `SPINHALF.spinZ_eigenspace_up` / `..._down` identify with
the spin-up and spin-down lines. -/
noncomputable def spinStateCount (C : ChemLean.Kernel.PhysicalConstants) : ℕ :=
  Module.finrank ℂ
      (SPINHALF.matrixEigenspace (SPINHALF.spin C .z) ((SPINHALF.hbar C : ℂ) / 2)) +
    Module.finrank ℂ
      (SPINHALF.matrixEigenspace (SPINHALF.spin C .z) (-((SPINHALF.hbar C : ℂ) / 2)))

/-- Symbol mapping B1: the left reduced Planck constant parameter equals the
right kernel-derived `hbar C`.  This is a convention about the same physical
constant, not a theorem of either interface. -/
def hbarMapping (C : ChemLean.Kernel.PhysicalConstants) (hbarL : ℝ) : Prop :=
  hbarL = SPINHALF.hbar C

/-- Symbol mapping B2: the two spin orientations counted by the left
`HEN.degeneracyWithSpin` coincide with the two one-dimensional `S_z`
eigenspaces counted by the right `spinStateCount`. -/
def spinMapping (C : ChemLean.Kernel.PhysicalConstants) : Prop :=
  2 = spinStateCount C

/-- Combined explicit bridge premise.  `Result` proves it at
`hbarL = SPINHALF.hbar C`; the semantic reading of the two symbol mappings is
recorded in `bridge_premises` of the report. -/
def bridgePremise (C : ChemLean.Kernel.PhysicalConstants) (hbarL : ℝ) : Prop :=
  hbarMapping C hbarL ∧ spinMapping C

/-- The left's per-shell orbital multiplicity `2l+1` (the number of integer
`m` values for a given integer `l`). -/
def orbitalShellMultiplicity (l : ℕ) : ℕ := 2 * l + 1

end ChemRelation
