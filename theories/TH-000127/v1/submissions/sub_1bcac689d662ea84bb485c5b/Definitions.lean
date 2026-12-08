import ChemLean.Kernel.Stoichiometry
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace CRN
open ChemLean.Kernel

def column {I R : Type*} (N : I → R → ℤ) (j : R) : ReactionStoichiometry I where
  coeff := fun i => (N i j : ℝ)

noncomputable def field {I R : Type*} [Fintype R] (N : I → R → ℤ)
    (v : (I → ℝ) → R → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, (column N j).coeff i * v x j

noncomputable def pool {I : Type*} [Fintype I] (y x : I → ℝ) : ℝ := ∑ i, y i * x i

end CRN
