import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import ChemLean.Kernel.Spectral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# CRABI — collective Tavis–Cummings Rabi splitting: definitions

Resonant single-excitation Tavis–Cummings model with `N` identical two-level
systems and one cavity mode. The single-excitation Hilbert space is modelled
as scalar (Eq. 1) `ℝ × (Fin N → ℝ)`: the first coordinate is the amplitude of
the one-photon state `|G,1⟩`, the second the atomic amplitudes `|e_j⟩`.

In units `ħ = 1` (energies in `s⁻¹`, i.e. angular frequencies) the
Hamiltonian is the linear map

`H(ψ, c) = (ω_c ψ + g Σ_j c_j,  fun j => ω_c c_j + g ψ)`

which is the rotating-frame form of
`H/ħ = ω_c a†a + (ω_c/2) Σ σ_zj + g Σ (a†σ_j⁻ + a σ_j⁺)` projected on the
single-excitation sector.
-/

namespace CRABI

/-- Single-excitation state space: `(photon amplitude, atomic amplitudes)`. -/
abbrev State (N : ℕ) := ℝ × (Fin N → ℝ)

/-- Scalar multiplication on states. -/
noncomputable def smulS {N : ℕ} (c : ℝ) (v : State N) : State N :=
  (c * v.1, fun j => c * v.2 j)

/-- Addition on states. -/
noncomputable def addS {N : ℕ} (u v : State N) : State N :=
  (u.1 + v.1, fun j => u.2 j + v.2 j)

/-- The one-photon state `|G,1⟩`. -/
noncomputable def photon (N : ℕ) : State N := (1, fun _ => 0)

/-- The `j`-th single-excitation atomic state `|g…e_j…g,0⟩`, kept as the
unit vector `e_j` so that `bright` can be written as an explicit average. -/
noncomputable def atomic (N : ℕ) (j : Fin N) : State N :=
  (0, fun k => if k = j then 1 else 0)

/-- The bright state `|B⟩ = N^{-1/2} Σ_j |e_j⟩`. -/
noncomputable def bright (N : ℕ) : State N :=
  (0, fun _ => 1 / Real.sqrt (N : ℝ))

/-- The (unnormalised) collective state with sign `σ`:
`|G,1⟩ + σ |B⟩`. The dressed states are `(1/√2)` times these. -/
noncomputable def dressed (N : ℕ) (σ : ℝ) : State N :=
  smulS (1 / Real.sqrt 2) (addS (photon N) (smulS σ (bright N)))

/-- The Hamiltonian in the single-excitation sector, in units `ħ = 1`. -/
noncomputable def ham (N : ℕ) (ω g : ℝ) (v : State N) : State N :=
  (ω * v.1 + g * (Finset.univ.sum (fun j : Fin N => v.2 j)),
   fun j => ω * v.2 j + g * v.1)

/-- Inner product of two single-excitation states. -/
noncomputable def dot {N : ℕ} (u v : State N) : ℝ :=
  u.1 * v.1 + Finset.univ.sum (fun j : Fin N => u.2 j * v.2 j)

/-- A state with zero photon amplitude and atom amplitudes orthogonal to the
bright state, `Σ_j c_j = 0`. -/
noncomputable def dark {N : ℕ} (c : Fin N → ℝ) : State N := (0, c)

/-- Condition for a collective atomic combination to be dark: its sum
vanishes. -/
def isDark {N : ℕ} (c : Fin N → ℝ) : Prop :=
  Finset.univ.sum (fun j : Fin N => c j) = 0

/-- Dressed energies `E_±/ħ = ω_c ± g√N`. -/
noncomputable def dressedEnergy (ω g : ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  ω + σ * g * Real.sqrt (N : ℝ)

/-- Splitting `Ω_N = 2 g √N`. -/
noncomputable def splitting (g : ℝ) (N : ℕ) : ℝ :=
  2 * g * Real.sqrt (N : ℝ)

/-- Coupling matrix element `g√N` between `|B⟩` and `|G,1⟩`. -/
noncomputable def coupling (g : ℝ) (N : ℕ) : ℝ := g * Real.sqrt (N : ℝ)

/-- The functional `c ↦ Σ_j c_j` whose kernel is the dark subspace. -/
noncomputable def sumLM (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun c => Finset.univ.sum (fun j : Fin N => c j)
  map_add' := by
    intro x y
    exact Finset.sum_add_distrib
  map_smul' := by
    intro a x
    simp [Finset.mul_sum]

/-- Energy dimension `M L² T⁻²`. -/
def energyDimension : ChemLean.Kernel.Dimension := ChemLean.Kernel.Dimension.energy

def energyConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E", unit := "J", reference := "atomic ground state" }

def couplingConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "g", unit := "1/s", reference := "rotating-wave single-excitation coupling" }

end CRABI
