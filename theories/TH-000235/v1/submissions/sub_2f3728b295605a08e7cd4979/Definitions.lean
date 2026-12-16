/-
Definitions for TH-000235:
Conical-Intersection Seam Accessibility in a Compact Confined Domain.

The nuclear-coordinate space `Q` is an arbitrary topological space, because the
two properties actually used by the card---continuity of the coefficient
functions and compactness of the confined domain `D`---are purely topological.
No metric, manifold, or finite-dimensional structure is assumed.

For continuous real coefficient functions `a`, `b`, and `d` the two-level
Hamiltonian is `H(q) = [[a q, b q], [b q, d q]]`, its adiabatic gap is
`ΔE(q) = sqrt((a q - d q)^2 + 4 (b q)^2)`, and the conical-intersection seam is
`C = {q | a q = d q ∧ b q = 0}`.  These definitions are local to this artifact;
the convention records reuse `ChemLean.Kernel.Units.QuantityConvention`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

namespace CISEAM

open ChemLean.Kernel

noncomputable section

/-- Convention record for the nuclear-coordinate space `Q`. -/
def nuclearCoordinateConvention : QuantityConvention :=
  { symbol := "Q"
    unit := "unspecified coordinate unit (abstract topological domain)"
    reference := "static nuclear-coordinate space carrying the compact confined domain D" }

/-- Convention record for the adiabatic gap `ΔE`. -/
def adiabaticGapConvention : QuantityConvention :=
  { symbol := "ΔE"
    unit := "energy unit (Joule in coherent SI)"
    reference := "adiabatic gap of the real symmetric two-level Hamiltonian H(q)" }

variable {Q : Type*} [TopologicalSpace Q]

/-- The real symmetric two-level Hamiltonian
`H(q) = [[a q, b q], [b q, d q]]`. -/
def hamiltonian (a b d : Q → ℝ) (q : Q) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a q, b q; b q, d q]

/-- The adiabatic gap
`ΔE(q) = sqrt((a q - d q)^2 + 4 (b q)^2)`. -/
def gap (a b d : Q → ℝ) (q : Q) : ℝ :=
  Real.sqrt ((a q - d q) ^ 2 + 4 * (b q) ^ 2)

/-- The two-level conical-intersection seam
`C = {q | a q = d q ∧ b q = 0}`. -/
def seam (a b d : Q → ℝ) : Set Q :=
  {q | a q = d q ∧ b q = 0}

/-- A continuous path whose closed parameter interval `[0, 1]` is mapped into
the confined domain `D`.  The image outside `[0, 1]` is irrelevant. -/
structure ConfinedPath (D : Set Q) where
  toFun : ℝ → Q
  continuous_toFun : Continuous toFun
  mem_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, toFun t ∈ D

end

end CISEAM
