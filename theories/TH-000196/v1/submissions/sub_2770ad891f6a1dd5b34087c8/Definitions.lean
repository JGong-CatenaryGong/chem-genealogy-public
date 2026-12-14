/-
  Definitions for TH-000196: Spin-One-Half Algebra and Pauli Matrix
  Representation.

  The spin-one-half intrinsic representation lives on `C^2`.  Matrices are
  `2 × 2` complex matrices, Pauli matrices are defined on the three coordinate
  axes, and spin operators are obtained by the card's scaling
  `S_i = hbar * sigma_i / 2`.  The reduced Planck constant is built from the
  kernel's positive Planck constant `PhysicalConstants.h` via `hbar = h / (2 pi)`
  (the kernel gap `reduced_planck_constant` is recorded in `report.json`).
-/

import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Matrix Complex

namespace SPINHALF

noncomputable section

/-- `2 × 2` complex matrices acting on the two-dimensional spin space `C^2`. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The three coordinate axes `x, y, z` used to index Pauli and spin matrices. -/
inductive Axis | x | y | z deriving DecidableEq, Repr

instance : Fintype Axis where
  elems := {Axis.x, Axis.y, Axis.z}
  complete := by intro a; cases a <;> simp

/-- Commutator `[A,B] = AB - BA`. -/
def commutator (A B : Mat2) : Mat2 := A * B - B * A

/-- Anticommutator `{A,B} = AB + BA`. -/
def anticommutator (A B : Mat2) : Mat2 := A * B + B * A

/-- The `2 × 2` identity matrix `I`. -/
def identity : Mat2 := 1

/-- The first Pauli matrix `sigma_x`. -/
def sigmaX : Mat2 := !![0, 1; 1, 0]

/-- The second Pauli matrix `sigma_y`. -/
def sigmaY : Mat2 := !![0, -I; I, 0]

/-- The third Pauli matrix `sigma_z`. -/
def sigmaZ : Mat2 := !![1, 0; 0, -1]

/-- Pauli matrices indexed by the axis `Axis`. -/
def pauli : Axis → Mat2
  | .x => sigmaX
  | .y => sigmaY
  | .z => sigmaZ

/-- The Levi-Civita symbol on the three coordinate axes, with values `1`, `-1`, `0`. -/
def leviCivita : Axis → Axis → Axis → ℤ
  | .x, .y, .z => 1
  | .y, .z, .x => 1
  | .z, .x, .y => 1
  | .x, .z, .y => -1
  | .z, .y, .x => -1
  | .y, .x, .z => -1
  | _, _, _ => 0

/-- The Kronecker delta `delta_{ij}` as a complex scalar `1` or `0`. -/
def kroneckerDelta (i j : Axis) : ℂ := if i = j then 1 else 0

/-- The reduced Planck constant `hbar = h / (2 pi)` derived from the kernel
    `PhysicalConstants.h`. -/
def hbar (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

/-- Spin operators for an arbitrary reduced Planck constant value `hb`:
    `S_i(hb) = (hb / 2) * sigma_i`. -/
def spinOf (hb : ℝ) (i : Axis) : Mat2 :=
  (((hb : ℂ) / 2) • pauli i)

/-- Spin-one-half operators `S_i = hbar * sigma_i / 2` using the kernel
    `PhysicalConstants`. -/
def spin (C : ChemLean.Kernel.PhysicalConstants) (i : Axis) : Mat2 :=
  spinOf (hbar C) i

/-- Total angular-momentum square `S^2 = S_x^2 + S_y^2 + S_z^2`. -/
def spinSquared (hb : ℝ) : Mat2 :=
  spinOf hb .x * spinOf hb .x + spinOf hb .y * spinOf hb .y +
    spinOf hb .z * spinOf hb .z

/-- A real unit vector `n = (x, y, z)` with `x^2 + y^2 + z^2 = 1`. -/
structure RealUnitVector where
  x : ℝ
  y : ℝ
  z : ℝ
  norm_sq : x ^ 2 + y ^ 2 + z ^ 2 = 1

/-- `n · sigma = n_x sigma_x + n_y sigma_y + n_z sigma_z`. -/
def nDotSigma (u : RealUnitVector) : Mat2 :=
  ((u.x : ℂ) • sigmaX + (u.y : ℂ) • sigmaY + (u.z : ℂ) • sigmaZ)

/-- `n · S` for an arbitrary reduced Planck constant value `hb`. -/
def nDotSpinOf (hb : ℝ) (u : RealUnitVector) : Mat2 :=
  (((hb : ℂ) / 2) • nDotSigma u)

/-- `n · S` for the physical reduced Planck constant from `PhysicalConstants`. -/
def nDotSpin (C : ChemLean.Kernel.PhysicalConstants) (u : RealUnitVector) : Mat2 :=
  nDotSpinOf (hbar C) u

/-- A nonzero column vector `v` is an eigenvector of `A` with eigenvalue `mu`
    if `A *ᵥ v = mu • v`. -/
def MatrixEigenvector (A : Mat2) (μ : ℂ) (v : Fin 2 → ℂ) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = μ • v

/-- `mu` is a matrix eigenvalue of `A` if an eigenvector exists. -/
def MatrixEigenvalue (A : Mat2) (μ : ℂ) : Prop :=
  ∃ v, MatrixEigenvector A μ v

/-- The spin-up basis vector `(1, 0)^T`. -/
def spinUp : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

/-- The spin-down basis vector `(0, 1)^T`. -/
def spinDown : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1

/-- The eigenspace of a `2 × 2` complex matrix `A` for a scalar `mu`, as a
    complex submodule of `C^2`. -/
def matrixEigenspace (A : Mat2) (μ : ℂ) : Submodule ℂ (Fin 2 → ℂ) :=
  Module.End.eigenspace (Matrix.mulVecLin A) μ

end

end SPINHALF
