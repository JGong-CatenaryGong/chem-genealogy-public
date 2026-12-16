/-
  Definitions for TH-000240 (FRENKEL2): Two-Site Frenkel Exciton
  Bright and Dark State Selection.

  Two localized site excitations with real onsite energy `E` and real
  intersite coupling `J` form the 2x2 Hamiltonian `H = [[E, J], [J, E]]`.
  The symmetric/antisymmetric eigenstates are `|±⟩ = (|1⟩ ± |2⟩)/√2` with
  energies `E ± J` and transition dipoles `μ_± = (μ_1 ± μ_2)/√2`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

noncomputable section

open scoped BigOperators

namespace FRENKEL2

/-- Transition-dipole vector in three-dimensional space, represented by its
    three real Cartesian components. -/
abbrev Dipole : Type := Fin 3 → ℝ

/-- Two-site exciton amplitude vector: components on site 1 and site 2. -/
abbrev SiteState : Type := Fin 2 → ℝ

/-- Site-basis state `|1⟩`. -/
def site1 : SiteState := fun i => if i = 0 then 1 else 0

/-- Site-basis state `|2⟩`. -/
def site2 : SiteState := fun i => if i = 1 then 1 else 0

/-- Symmetric eigenstate `|+⟩ = (|1⟩ + |2⟩)/√2`. -/
def psiPlus : SiteState := fun i => (site1 i + site2 i) / Real.sqrt 2

/-- Antisymmetric eigenstate `|-⟩ = (|1⟩ - |2⟩)/√2`. -/
def psiMinus : SiteState := fun i => (site1 i - site2 i) / Real.sqrt 2

/-- The two-site Frenkel Hamiltonian matrix `H = [[E, J], [J, E]]`. -/
def hamiltonian (E J : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then E else J

/-- Action `H v` of the Hamiltonian matrix on a two-component amplitude vector. -/
def hamiltonianMul (E J : ℝ) (v : SiteState) : SiteState :=
  fun i => ∑ j : Fin 2, hamiltonian E J i j * v j

/-- Energy eigenvalue of the `+` eigenstate, `E_+ = E + J`. -/
def plusEnergy (E J : ℝ) : ℝ := E + J

/-- Energy eigenvalue of the `-` eigenstate, `E_- = E - J`. -/
def minusEnergy (E J : ℝ) : ℝ := E - J

/-- Eigenstate equations: `H |+⟩ = E_+ |+⟩` and `H |-⟩ = E_- |-⟩`. -/
def EigenstateEquations (E J : ℝ) : Prop :=
  hamiltonianMul E J psiPlus = plusEnergy E J • psiPlus ∧
  hamiltonianMul E J psiMinus = minusEnergy E J • psiMinus

/-- Dot product of two transition-dipole vectors. -/
def dipoleDot (a b : Dipole) : ℝ := ∑ i : Fin 3, a i * b i

/-- Squared norm `|μ|^2` of a transition-dipole vector. -/
def dipoleNormSq (a : Dipole) : ℝ := dipoleDot a a

/-- Transition dipole of a two-site superposition
    `v = c_1 |1⟩ + c_2 |2⟩`: `μ(v) = c_1 μ_1 + c_2 μ_2`. -/
def transitionDipole (mu1 mu2 : Dipole) (v : SiteState) : Dipole :=
  fun k => v 0 * mu1 k + v 1 * mu2 k

/-- Transition dipole of the `+` eigenstate, `μ_+ = (μ_1 + μ_2)/√2`. -/
def muPlus (mu1 mu2 : Dipole) : Dipole :=
  fun k => (mu1 k + mu2 k) / Real.sqrt 2

/-- Transition dipole of the `-` eigenstate, `μ_- = (μ_1 - μ_2)/√2`. -/
def muMinus (mu1 mu2 : Dipole) : Dipole :=
  fun k => (mu1 k - mu2 k) / Real.sqrt 2

/-- Radiative rate model: rate proportional to squared transition dipole,
    `k_rad = κ |μ|^2`, with proportionality constant `κ`. -/
def radiativeRate (kappa : ℝ) (mu : Dipole) : ℝ := kappa * dipoleNormSq mu

/-- Monomer reference radiative rate `κ |μ|^2`. -/
def monomerRate (kappa : ℝ) (mu : Dipole) : ℝ := kappa * dipoleNormSq mu

/-- Parallel-dipole (`μ_1 = μ_2 = μ`) selection rules:
    the `+` state is bright with `|μ_+|^2 = 2|μ|^2` and the `-` state is dark. -/
def ParallelSelection (mu : Dipole) : Prop :=
  dipoleNormSq (muPlus mu mu) = 2 * dipoleNormSq mu ∧
  dipoleNormSq (muMinus mu mu) = 0

/-- Antiparallel-dipole (`μ_1 = -μ_2 = μ`) selection rules:
    the `+` state is dark and the `-` state is bright with `|μ_-|^2 = 2|μ|^2`. -/
def AntiparallelSelection (mu : Dipole) : Prop :=
  dipoleNormSq (muPlus mu (-mu)) = 0 ∧
  dipoleNormSq (muMinus mu (-mu)) = 2 * dipoleNormSq mu

/-- Radiative-rate form of the parallel-dipole selection rules:
    the bright channel is twice the monomer rate and the dark channel vanishes. -/
def ParallelRadiativeSelection (kappa : ℝ) (mu : Dipole) : Prop :=
  radiativeRate kappa (muPlus mu mu) = 2 * monomerRate kappa mu ∧
  radiativeRate kappa (muMinus mu mu) = 0

/-- Radiative-rate form of the antiparallel-dipole selection rules:
    the `+` channel is dark and the `-` channel is twice the monomer rate. -/
def AntiparallelRadiativeSelection (kappa : ℝ) (mu : Dipole) : Prop :=
  radiativeRate kappa (muPlus mu (-mu)) = 0 ∧
  radiativeRate kappa (muMinus mu (-mu)) = 2 * monomerRate kappa mu

/-- Bundled two-site Frenkel selection statement: eigenstate equations,
    parallel/antiparallel dipole selection rules, and the corresponding
    radiative-rate laws. -/
def FrenkelSelectionStatement (E J kappa : ℝ) (mu : Dipole) : Prop :=
  EigenstateEquations E J ∧
  ParallelSelection mu ∧
  AntiparallelSelection mu ∧
  ParallelRadiativeSelection kappa mu ∧
  AntiparallelRadiativeSelection kappa mu

/-- Unit and reference-state convention for the two-site Frenkel model. -/
def frenkelConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "E, J, E_±, μ_1, μ_2, μ_±"
  unit := "coherent energy unit for E, J, E_±; coherent dipole unit for μ vectors with |μ|^2 = Σ_k μ_k^2"
  reference := "fixed-geometry pure two-site Frenkel model; zero of energy at onsite excitation E; no vibronic coupling, charge-transfer mixing, disorder or excimer relaxation"

end FRENKEL2
