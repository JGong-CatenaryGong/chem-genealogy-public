/-
Definitions for TH-000265: RRKM Microcanonical Unimolecular Rate and Threshold.

A single unimolecular channel is described inside one fixed energy and
conserved-symmetry sector by:

* a threshold `E0` (zero-point-corrected, measured from the reactant ground
  state, in J);
* a finite family of orthogonal-mode transition-state energies `ε_j^‡` (in J,
  excluding the reaction coordinate; path degeneracy is represented by repeated
  entries in the family);
* the reactant density of active states `ρ(E)` (in J⁻¹);
* Planck's constant `h` (in J·s), supplied with positivity by the shared kernel
  `ChemLean.Kernel.PhysicalConstants` record.

The step counting function is `Θ(x) = 1` for `x ≥ 0` and `0` otherwise, the
transition-state sum of states is `N^‡(ε) = ∑_j Θ(ε - ε_j^‡)`, and the RRKM rate
is `k(E) = 0` for `E < E0` and `k(E) = N^‡(E - E0) / (h * ρ(E))` for `E > E0`.
The value at `E = E0` is not fixed by the card; as a totalization convention the
formula branch is used there.  Units are documented by the `QuantityConvention`
records below; all numerical quantities are Lean real numbers.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace RRKM

noncomputable section

/-- Unit and reference convention for the energy variables `E`, `E0`, `ε`, `ε_j^‡`.
All energies are measured from the reactant ground state and expressed in joule. -/
def energyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E, E0, ε, ε_j^‡"
    unit := "J"
    reference := "total internal energy measured from the reactant ground state; zero-point-corrected threshold" }

/-- Unit convention for the reactant density of active states `ρ(E)`. -/
def densityConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "ρ(E)"
    unit := "J^-1"
    reference := "density of reactant active states per unit total energy in the fixed symmetry sector" }

/-- Unit convention for the transition-state sum of states `N^‡`. -/
def stateSumConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "N^‡(ε)"
    unit := "dimensionless (state count)"
    reference := "sum of orthogonal-mode states excluding the reaction coordinate, with path degeneracy included in the sum" }

/-- Unit convention for the microcanonical rate `k(E)`. -/
def rateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k(E)"
    unit := "s^-1"
    reference := "fixed-energy single-channel RRKM rate" }

/-- Unit convention for Planck's constant `h`. -/
def actionConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "h"
    unit := "J s"
    reference := "Planck constant supplied by the kernel PhysicalConstants record" }

/-- The step counting function `Θ(x) = 1` for `x ≥ 0` and `0` otherwise. -/
def theta (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- A single unimolecular channel in one fixed energy and conserved-symmetry sector.

`tsEnergy j` lists the orthogonal-mode transition-state energies (excluding the
reaction coordinate).  Path degeneracy is included in the transition-state sum by
listing the same energy once for each path; `Channel.pathLift` makes this operation
explicit.  `threshold` is the zero-point-corrected threshold `E0` and `density` is
the reactant density of active states `ρ`.  The conserved-symmetry sector is held
fixed for the whole channel and is recorded by the label `sectorLabel`; no sum over
sectors is taken. -/
structure Channel (ι : Type*) [Fintype ι] where
  constants : ChemLean.Kernel.PhysicalConstants
  sectorLabel : String := "single conserved-symmetry sector"
  threshold : ℝ
  tsEnergy : ι → ℝ
  density : ℝ → ℝ

variable {ι : Type*} [Fintype ι]

/-- Duplicate every orthogonal-mode level `d` times, modelling path degeneracy in
the transition-state sum. -/
def Channel.pathLift (C : Channel ι) (d : ℕ) : Channel (ι × Fin d) where
  constants := C.constants
  sectorLabel := C.sectorLabel
  threshold := C.threshold
  tsEnergy := fun p => C.tsEnergy p.1
  density := C.density

/-- Transition-state sum of states `N^‡(ε) = ∑_j Θ(ε - ε_j^‡)`, with path
degeneracy included through repeated energies in the index family. -/
def tsSum (C : Channel ι) (ε : ℝ) : ℝ :=
  ∑ j : ι, theta (ε - C.tsEnergy j)

/-- RRKM microcanonical rate constant `k(E)`.  For `E < E0` it is `0`; for `E > E0`
it is `N^‡(E - E0) / (h * ρ(E))`.  The card does not prescribe the value at
`E = E0`; the formula branch is used there as a totalization convention.  When
`ρ(E) = 0` Lean evaluates the division to `0`; the card makes no claim in that
case. -/
def rate (C : Channel ι) (E : ℝ) : ℝ :=
  if E < C.threshold then 0
  else tsSum C (E - C.threshold) / (C.constants.h * C.density E)

end

end RRKM
