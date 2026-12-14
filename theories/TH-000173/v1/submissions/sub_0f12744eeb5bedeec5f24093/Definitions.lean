import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped InnerProductSpace ComplexOrder ComplexInnerProductSpace

namespace LEIG
noncomputable section

def hbar (C : ChemLean.Kernel.PhysicalConstants) : ℝ := C.h / (2 * Real.pi)
theorem hbar_pos (C : ChemLean.Kernel.PhysicalConstants) : 0 < hbar C := by
  unfold hbar
  exact div_pos C.h_pos (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure AngularMomentum (C : ChemLean.Kernel.PhysicalConstants) where
  Lx : H →ₗ[ℂ] H
  Ly : H →ₗ[ℂ] H
  Lz : H →ₗ[ℂ] H
  symmetric_x : Lx.IsSymmetric
  symmetric_y : Ly.IsSymmetric
  symmetric_z : Lz.IsSymmetric
  comm_xy : Lx * Ly - Ly * Lx = Complex.I • (hbar C • Lz)
  comm_yz : Ly * Lz - Lz * Ly = Complex.I • (hbar C • Lx)
  comm_zx : Lz * Lx - Lx * Lz = Complex.I • (hbar C • Ly)


namespace AngularMomentum

def L2 (A : AngularMomentum (H := H) C) : H →ₗ[ℂ] H :=
  A.Lx * A.Lx + A.Ly * A.Ly + A.Lz * A.Lz

def Lplus (A : AngularMomentum (H := H) C) : H →ₗ[ℂ] H :=
  A.Lx + Complex.I • A.Ly

def Lminus (A : AngularMomentum (H := H) C) : H →ₗ[ℂ] H :=
  A.Lx - Complex.I • A.Ly

def cCoeff (C : ChemLean.Kernel.PhysicalConstants) : ℂ := Complex.I * (hbar C : ℂ)

def ladderVec (A : AngularMomentum (H := H) C) (v : H) (n : ℕ) : H := (A.Lplus ^ n) v

def coeffPlus (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) (m : ℤ) : ℝ :=
  ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)) * (hbar C)^2

def coeffMinus (C : ChemLean.Kernel.PhysicalConstants) (l : ℕ) (m : ℤ) : ℝ :=
  ((l : ℝ) * ((l : ℝ) + 1) - (m : ℝ) * ((m : ℝ) - 1)) * (hbar C)^2

def weight (l n : ℕ) : ℤ := (n : ℤ) - (l : ℤ)

structure LowestWeight (A : AngularMomentum (H := H) C) (l : ℕ) where
  vec : H
  ne_zero : vec ≠ 0
  L2_eigen : A.L2 vec = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • vec
  Lz_eigen : A.Lz vec = ((-(l : ℤ) : ℂ) * (hbar C : ℂ)) • vec
  Lminus_zero : A.Lminus vec = 0

def IsLadderState (A : AngularMomentum (H := H) C) (l n : ℕ) (w : H) : Prop :=
  w ≠ 0 ∧
  A.L2 w = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • w ∧
  A.Lz w = (((weight l n : ℤ) : ℂ) * (hbar C : ℂ)) • w

structure JointEigenvector (A : AngularMomentum (H := H) C) (l : ℕ) (m : ℤ) where
  vec : H
  ne_zero : vec ≠ 0
  L2_eigen : A.L2 vec = ((l : ℂ) * ((l : ℂ) + 1) * ((hbar C : ℂ))^2) • vec
  Lz_eigen : A.Lz vec = ((m : ℂ) * (hbar C : ℂ)) • vec

end AngularMomentum
end
end LEIG
