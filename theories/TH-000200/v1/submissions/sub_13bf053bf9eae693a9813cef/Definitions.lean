/-
  Definitions for TH-000200: Rigid Rotor and Rotational Energy Spectrum.

  TH-000200 定义层：刚性线性转子的约化质量、转动惯量、约化 Planck 常量、
  转动常量、转动能级、磁量子数集合与简并度、电偶极选择定则与跃迁波数。
  物理常量与量纲/单位接口复用 `ChemLean.Kernel.Units` 与
  `ChemLean.Kernel.Dimensions`。
-/
import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open ChemLean.Kernel

namespace ROTOR

/-- Dimension of a moment of inertia: mass times length squared (kg m²). -/
def momentOfInertiaDimension : Dimension :=
  Dimension.mass + Dimension.length.pow 2

/-- A rigid linear rotor with fixed internuclear separation `re > 0`, positive
    masses `m1, m2`, and explicit positive physical constants `h` and `c`.
    刚性线性转子模型参数：固定间距 `re > 0`、正质量 `m1, m2` 以及显式正的
    物理常量 `h` 与 `c`。 -/
structure RigidRotor where
  m1 : ℝ
  m2 : ℝ
  re : ℝ
  constants : PhysicalConstants
  m1_pos : 0 < m1
  m2_pos : 0 < m2
  re_pos : 0 < re

namespace RigidRotor

variable (R : RigidRotor)

/-- Reduced mass μ = m₁ m₂ / (m₁ + m₂). -/
noncomputable def reducedMass : ℝ := R.m1 * R.m2 / (R.m1 + R.m2)

/-- Moment of inertia I = μ r_e² in kg m². -/
noncomputable def momentOfInertia : ℝ := R.reducedMass * R.re ^ 2

/-- Reduced Planck constant ħ = h / (2π), derived from the kernel's `h`. -/
noncomputable def hbar : ℝ := R.constants.h / (2 * Real.pi)

/-- Rotational constant B = ħ² / (2I) in joules. -/
noncomputable def rotationalConstant : ℝ := R.hbar ^ 2 / (2 * R.momentOfInertia)

/-- Wavenumber rotational constant B̃ = B / (h c) in m⁻¹. -/
noncomputable def wavenumberConstant : ℝ :=
  R.rotationalConstant / (R.constants.h * R.constants.cLight)

/-- Eigenvalue of L² for angular-momentum quantum number J: ħ² J(J+1). -/
noncomputable def angularMomentumSquaredEigenvalue (J : ℕ) : ℝ :=
  R.hbar ^ 2 * (J : ℝ) * ((J : ℝ) + 1)

/-- Rotational energy level E_J = ħ² J(J+1) / (2I) = L² eigenvalue / (2I). -/
noncomputable def energy (J : ℕ) : ℝ :=
  R.angularMomentumSquaredEigenvalue J / (2 * R.momentOfInertia)

/-- Integer magnetic quantum numbers m_J with -J ≤ m_J ≤ J. -/
def magneticQuantumNumbers (J : ℕ) : Finset ℤ :=
  Finset.Icc (-(J : ℤ)) (J : ℤ)

/-- Degeneracy of rotational level J, i.e. the number of allowed m_J values. -/
def degeneracy (J : ℕ) : ℕ := (magneticQuantumNumbers J).card

/-- Energy of the state labelled by (J, m_J); all m_J in [-J,J] share `energy J`. -/
noncomputable def stateEnergy (J : ℕ) (_m : ℤ) : ℝ := R.energy J

/-- Electric-dipole selection rule ΔJ = ±1 (for `J, J' : ℕ`). -/
def AllowedDipoleTransition (J J' : ℕ) : Prop :=
  J' = J + 1 ∨ J = J' + 1

/-- Signed wavenumber of a transition J' ← J:
    (E_J' - E_J)/(h c). Positive for absorption J' = J + 1. -/
noncomputable def transitionWavenumberBetween (J J' : ℕ) : ℝ :=
  (R.energy J' - R.energy J) / (R.constants.h * R.constants.cLight)

/-- Absorption-line wavenumber for the ΔJ = +1 transition J → J+1. -/
noncomputable def absorptionWavenumber (J : ℕ) : ℝ :=
  R.transitionWavenumberBetween J (J + 1)

/-! Dimension-tagged quantities for interface and unit conventions. -/

noncomputable def momentOfInertiaQuantity : Quantity momentOfInertiaDimension :=
  ⟨R.momentOfInertia⟩

noncomputable def rotationalConstantQuantity : Quantity Dimension.energy :=
  ⟨R.rotationalConstant⟩

noncomputable def wavenumberConstantQuantity : Quantity Dimension.wavenumber :=
  ⟨R.wavenumberConstant⟩

noncomputable def absorptionWavenumberQuantity (J : ℕ) : Quantity Dimension.wavenumber :=
  ⟨R.absorptionWavenumber J⟩

end RigidRotor

/-- Fixed reference is the J = 0 ground level with E_0 = 0; vacuum wavenumbers in m⁻¹. -/
def rotorQuantityConvention : QuantityConvention :=
  { symbol := "ν̃", unit := "m^-1", reference := "vacuum wavenumber, E_0 = 0" }

end ROTOR
