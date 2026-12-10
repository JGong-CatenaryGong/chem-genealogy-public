import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units

/-!
# Rabi oscillations: definitions

Rotating-wave two-level model.  The Hamiltonian is written in units of `ħ`,
so that `rabiMatrix Δ Ω` represents `H / ħ = [[-Δ/2, Ω/2], [Ω/2, Δ/2]]`
with angular-frequency units for `Δ` and `Ω`.
-/

set_option maxHeartbeats 800000

namespace RABI

open Matrix

/-- The rotating-frame two-level Hamiltonian `H / ħ = !![-(Δ/2), Ω/2; Ω/2, Δ/2]`. -/
noncomputable def rabiMatrix (Delta Omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(Delta / 2), Omega / 2; Omega / 2, Delta / 2]

/-- Generalized Rabi frequency `Ω_R = √(Δ² + Ω²)`. -/
noncomputable def generalizedRabiFrequency (Delta Omega : ℝ) : ℝ :=
  Real.sqrt (Delta ^ 2 + Omega ^ 2)

/-- Maximum transfer amplitude `Ω² / (Δ² + Ω²)`. -/
noncomputable def transferAmplitude (Delta Omega : ℝ) : ℝ :=
  Omega ^ 2 / (Delta ^ 2 + Omega ^ 2)

/-- Excited-state probability `P_e(t) = (Ω²/(Δ²+Ω²)) sin²(Ω_R t / 2)`. -/
noncomputable def excitedProbability (Delta Omega t : ℝ) : ℝ :=
  transferAmplitude Delta Omega * Real.sin (generalizedRabiFrequency Delta Omega * t / 2) ^ 2

/-- The Rabi frequency is an angular frequency, measured in `Dimension.frequency`. -/
def rabiFrequencyDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.frequency

/-- Reading of the generalized Rabi frequency in hertz through the kernel unit system. -/
noncomputable def rabiFrequencyInHertz (Delta Omega : ℝ) : ℝ :=
  ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.hertz
    (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.hertz
      (generalizedRabiFrequency Delta Omega))

/-- Exact resonance: zero detuning. -/
def atResonance (Delta : ℝ) : Prop := Delta = 0

end RABI
