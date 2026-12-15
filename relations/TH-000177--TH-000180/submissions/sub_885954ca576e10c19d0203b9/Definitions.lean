/-
Bridge vocabulary for the relation study TH-000177 (MBD) ↔ TH-000180 (REGSOL).

The two artifacts are stated in disjoint vocabularies — molecular kinetic theory
on the left, molar solution thermodynamics on the right — but they draw their
constants from the same kernel record `ChemLean.Kernel.PhysicalConstants`, whose
field `R_eq : R = NA * kB` is a kernel theorem.  This file fixes:

* `SharedConstants` — the explicit bridge premise that both artifacts use one and
  the same `PhysicalConstants` record;
* `molarMass` / `molecularInteraction` — the molar ↔ molecular dictionary
  `M = N_A m`, `w = W / N_A` (conventions, not physical assumptions);
* `kineticEnergy` — the left theory's molecular kinetic energy `½ m v²`;
* `molecularInteractionEnergy` — the right theory's *curvature* energy per
  molecule, `2 (W/N_A) x (1-x)`.

The main statement of `Statements.lean` is that both theories' distinguished
loci are the level set `energy = k_B T` of these two energy functions.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel
open ChemLean

noncomputable section

/-! ## The explicit bridge premise -/

/-- **Bridge premise BR-SAME-RECORD.**  The regular-solution model `M` and the
Maxwell–Boltzmann statement use the same kernel constant record `C`.  This is an
explicit hypothesis of the relation: the two accepted artifacts each quantify
over an arbitrary `PhysicalConstants`, so identifying the two records is not a
theorem of either side. -/
structure SharedConstants (C : PhysicalConstants) (M : REGSOL.Model) : Prop where
  /-- The two artifacts use one and the same constant record. -/
  constants_eq : C = M.constants

/-! ## The molar ↔ molecular dictionary -/

/-- Molar mass induced by a molecular mass, `M_mol = N_A m` (`kg mol⁻¹`).
This is a unit convention, not a new physical assumption. -/
def molarMass (C : PhysicalConstants) (m : ℝ) : ℝ := C.NA * m

/-- Interaction energy per molecule induced by the molar parameter `W`,
`w = W / N_A` (`J` per molecule).  A unit convention. -/
def molecularInteraction (C : PhysicalConstants) (W : ℝ) : ℝ := W / C.NA

/-! ## The two energy functions -/

/-- Molecular kinetic energy of a molecule of mass `m` moving at speed `v`:
`E_kin = ½ m v²` (`J`). -/
def kineticEnergy (m v : ℝ) : ℝ := m * v ^ 2 / 2

/-- The regular solution's interaction energy per molecule, `w x (1-x)`, multiplied
by the factor `2` produced by differentiating the quadratic interaction twice:
the *curvature* energy `2 w x (1-x)` (`J` per molecule).  This is the quantity
that the spinodal condition balances against the thermal energy. -/
def molecularInteractionEnergy (C : PhysicalConstants) (W x : ℝ) : ℝ :=
  2 * molecularInteraction C W * (x * (1 - x))

end

end ChemRelation