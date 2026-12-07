import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SD

def orbitalMatrix {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => χ j (x i))

noncomputable def wave {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X) : ℂ :=
  ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) * (orbitalMatrix χ x).det

end SD
