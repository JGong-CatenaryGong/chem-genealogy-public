/-
  ChemLean — Exact Kohn–Sham ionization-potential theorem and piecewise linearity
  (TH-000218), definitions.

  精确 Kohn–Sham 电离势定理与分段线性：定义。

  Numerical energies are real values in coherent SI joules.  `energyQuantity`,
  `homoQuantity` and `ionizationQuantity` expose the same values with the shared
  kernel energy dimension.  The physical laws reported on the Theory Card are
  explicit fields of `ExactKSModel`; no derivation from an unformalized many-body
  Hamiltonian is claimed.

  数值能量采用相干 SI 单位焦耳；`energyQuantity`、`homoQuantity` 和
  `ionizationQuantity` 以共享 kernel 的能量量纲暴露同一数值。理论卡报告的物理定律是
  `ExactKSModel` 的显式字段，不声称从未形式化的多体 Hamilton 量推导它们。
-/
import ChemLean.Kernel.Units

namespace ChemLean.KSIPT

open ChemLean.Kernel

/-- Coherent-SI energy quantities, used at the kernel interface. -/
abbrev Energy : Type := Quantity Dimension.energy

/--
Data and exact-theory laws for a fractional-electron Kohn–Sham model.

`GroundState` records existence of an integer-electron ground state, while
`AllowedMixture M δ` records the allowed statistical mixture between the `M`- and
`(M+1)`-electron ground states.  The four `Exact...` propositions and their proof
fields make the physical setting explicit: exact interacting and Kohn–Sham systems,
exact ground states, and the usual Coulombic external potential.

The fields `homo_energy`, `energy_ionization`, `ionizationEnergy_pos` and
`energy_affine` are the two exact physical laws stated on the Theory Card.  They
are hypotheses of this mathematical model, not conclusions derived here from a
Hilbert-space Hamiltonian.
-/
structure ExactKSModel where
  energy : ℝ → ℝ
  homoEnergy : ℤ → ℝ
  ionizationEnergy : ℤ → ℝ
  GroundState : ℤ → Prop
  AllowedMixture : ℤ → ℝ → Prop
  ExactInteractingSystem : Prop
  ExactKohnShamSystem : Prop
  ExactGroundStates : Prop
  UsualCoulombExternalPotential : Prop
  exactInteractingSystem : ExactInteractingSystem
  exactKohnShamSystem : ExactKohnShamSystem
  exactGroundStates : ExactGroundStates
  usualCoulombExternalPotential : UsualCoulombExternalPotential
  homo_energy : ∀ N : ℤ, GroundState N → GroundState (N - 1) →
    -homoEnergy N = energy ((N - 1 : ℤ) : ℝ) - energy (N : ℝ)
  energy_ionization : ∀ N : ℤ, GroundState N → GroundState (N - 1) →
    energy ((N - 1 : ℤ) : ℝ) - energy (N : ℝ) = ionizationEnergy N
  ionizationEnergy_pos : ∀ N : ℤ, GroundState N → GroundState (N - 1) →
    0 < ionizationEnergy N
  energy_affine : ∀ (M : ℤ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    GroundState M → GroundState (M + 1) → AllowedMixture M δ →
    energy ((M : ℝ) + δ) =
      (1 - δ) * energy (M : ℝ) + δ * energy ((M + 1 : ℤ) : ℝ)

namespace ExactKSModel

/-- Every fraction in the closed unit interval over `M` has the required endpoint
    ground states and an allowed statistical mixture. -/
def IntervalAdmissible (S : ExactKSModel) (M : ℤ) : Prop :=
  S.GroundState M ∧ S.GroundState (M + 1) ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → S.AllowedMixture M δ

/-- Exact ground-state energy as a kernel energy quantity. -/
def energyQuantity (S : ExactKSModel) (x : ℝ) : Energy := ⟨S.energy x⟩

/-- Exact Kohn–Sham HOMO energy as a kernel energy quantity. -/
def homoQuantity (S : ExactKSModel) (N : ℤ) : Energy := ⟨S.homoEnergy N⟩

/-- First ionization energy as a kernel energy quantity. -/
def ionizationQuantity (S : ExactKSModel) (N : ℤ) : Energy := ⟨S.ionizationEnergy N⟩

end ExactKSModel

/-- Slope on the interval immediately to the right of integer `M`, in joules per
    unit electron number. -/
def rightSlope (E : ℝ → ℝ) (M : ℤ) : ℝ :=
  E ((M + 1 : ℤ) : ℝ) - E (M : ℝ)

/-- Slope on the interval immediately to the left of integer `M`, in joules per
    unit electron number. -/
def leftSlope (E : ℝ → ℝ) (M : ℤ) : ℝ :=
  E (M : ℝ) - E ((M - 1 : ℤ) : ℝ)

/-- Difference of right and left interval slopes.  It may be zero or nonzero;
    this definition does not assert that every exact system has a kink. -/
def derivativeJump (E : ℝ → ℝ) (M : ℤ) : ℝ :=
  rightSlope E M - leftSlope E M

/-- A concrete continuous energy curve with unequal one-sided interval slopes at
    zero: `-x` for `x ≤ 0` and `-2x` for `x ≥ 0`. -/
noncomputable def kinkEnergy (x : ℝ) : ℝ := -(3 * x) / 2 - |x| / 2

end ChemLean.KSIPT
