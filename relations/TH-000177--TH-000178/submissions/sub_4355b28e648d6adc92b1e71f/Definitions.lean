/-
Relation TH-000177 (ChemLean.MBD, Maxwell–Boltzmann speed distribution)
         → TH-000178 (ACT, fugacity coefficient and thermodynamic activity).

This file defines the explicit bridge premise connecting the two accepted
interfaces and the symbol mappings used in the relation statement.  The bridge
premise is the only physical input not already contained in either theory:
the classical kinetic-theory pressure identity
`P V_m = (1/3) N_A m ⟨v²⟩`, where `⟨v²⟩` is the second moment of the speed
density formalised on the left.  It is kept as an explicit hypothesis.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel ChemLean.MBD ACT MeasureTheory Filter
open scoped Topology

noncomputable section

/-- **Bridge premise BP1 (kinetic-pressure identity).**
For a pure gas at positive pressure `P` with molar volume `Vm P`, the pressure
equals the kinetic pressure of the Maxwell–Boltzmann gas:
`P * Vm P = (1/3) * N_A * m * ∫₀^∞ v² f(v) dv`, where
`f = ChemLean.MBD.speedDensityMT C.kB m T` is the left theory's speed density and
`C : ChemLean.Kernel.PhysicalConstants` supplies `R = N_A * k_B` and positivity.
-/
def bridgePremise (C : PhysicalConstants) (m T : ℝ) (Vm : ℝ → ℝ) : Prop :=
  ∀ P : ℝ, 0 < P →
    P * Vm P = (1 / 3) * C.NA * m *
      ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * ChemLean.MBD.speedDensityMT C.kB m T v

/-- Symbol mapping for the molar gas constant: right `R` ↦ kernel
`PhysicalConstants.R` (which carries the kernel identity `R = N_A * k_B`). -/
def mappedGasConstant (C : PhysicalConstants) : ℝ := C.R

/-- Symbol mapping for the temperature: right `T` ↦ left temperature `T`. -/
def mappedTemperature (T : ℝ) : ℝ := T

/-- Symbol mapping for the molar volume: right `Vm` ↦ the kinetic-theory molar
volume function `Vm` constrained by `bridgePremise`. -/
def mappedMolarVolume (Vm : ℝ → ℝ) : ℝ → ℝ := Vm

/-- Symbol mapping for the fugacity on the ideal-gas branch furnished by the
left theory: right `f(P)` ↦ `P` (so that `f/P → 1` as `P → 0⁺`). -/
def mappedFugacity : ℝ → ℝ := fun P => P

/-- Symbol mapping for the molar chemical potential: right `μ(P)` ↦
`R T ln P` (the integration constant is fixed by `μ° = 0` at `P° = 1`). -/
def mappedChemicalPotential (C : PhysicalConstants) (T : ℝ) : ℝ → ℝ :=
  fun P => C.R * T * Real.log P

/-- Symbol mapping for the fugacity coefficient: right `φ` ↦
`ACT.fugacityCoefficient mappedFugacity`. -/
def mappedPhi : ℝ → ℝ := ACT.fugacityCoefficient mappedFugacity

/-- Symbol mapping for the activity: right `a(P)` ↦
`ACT.thermodynamicActivity mappedFugacity Pstd`. -/
def mappedActivity (Pstd : ℝ) : ℝ → ℝ :=
  ACT.thermodynamicActivity mappedFugacity Pstd

/-- Symbol mapping for the compression factor: right `Z` ↦
`ACT.compressionFactor C.R T Vm`. -/
def mappedCompressionFactor (C : PhysicalConstants) (T : ℝ) (Vm : ℝ → ℝ) : ℝ → ℝ :=
  ACT.compressionFactor C.R T Vm

end

end ChemRelation