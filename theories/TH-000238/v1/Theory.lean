import Definitions
import Statements
import Proofs

/-!
# Preformed Dimer Mass-Action Population Model (TH-000238)

This artifact formalizes the static equilibrium population of a preformed
ground-state dimer under the mass-action association model `2M ⇌ D`.  With
association constant `K = [D]/[M]^2 > 0` and total monomer-unit concentration
`C = [M] + 2[D] > 0`, the unique positive solution is

  m = [M] = (√(1 + 8KC) - 1)/(4K),    d = [D] = K m^2 = (C - m)/2,

with monomer and dimer-unit fractions

  m/C = 2/(1 + √(1 + 8KC)),    2d/C = 1 - m/C.

The main result `DIMEREQ.equilibrium_characterization` proves existence and
uniqueness of this positive solution and records `d = (C - m)/2`.  The
fraction formulas are `DIMEREQ.monomerFraction_eq` and
`DIMEREQ.dimerFraction_eq`, and the strict population shifts are
`DIMEREQ.monomerFraction_lt_of_lt` and `DIMEREQ.dimerFraction_lt_of_lt`.

The artifact concerns ground-state association only.  It provides a static
population baseline; it does not assert that the dimer emits light and it does
not represent an excimer formed after excitation or any diffusion-dependent
process.
-/
