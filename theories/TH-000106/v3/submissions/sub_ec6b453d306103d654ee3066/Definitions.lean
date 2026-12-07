import ChemLean.Kernel.StatMech
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MLJ
open ChemLean.Kernel
noncomputable section
variable {I J H : Type*}

def prefactor (β Λ Δ ℏ : ℝ) : ℝ := Δ^2 / ℏ * Real.sqrt (Real.pi * β / Λ)

def profile (β Λ ε e₀ e₁ : ℝ) : ℝ :=
  Real.exp (-β * (Λ - ε + e₁ - e₀)^2 / (4 * Λ))

def overlapSq [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) : ℝ :=
  ‖inner ℂ u v‖^2

def reactant [Fintype I] [Nonempty I] (β : ℝ) (hβ : 0 < β) (e : I → ℝ) :
    DiscreteEnsemble I where
  energy := e
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => zero_lt_one
  beta := β
  beta_pos := hβ
  nonempty := inferInstance

variable [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def channel (E : DiscreteEnsemble I) (Λ Δ ℏ ε : ℝ) (e : J → ℝ)
    (u : I → H) (v : J → H) (i : I) (j : J) : ℝ :=
  prefactor E.beta Λ Δ ℏ * E.prob i * overlapSq (u i) (v j) *
    profile E.beta Λ ε (E.energy i) (e j)

def totalRate [Fintype J] (E : DiscreteEnsemble I) (Λ Δ ℏ ε : ℝ) (e : J → ℝ)
    (u : I → H) (v : J → H) : ℝ :=
  prefactor E.beta Λ Δ ℏ * E.ensembleAverage (fun i =>
    ∑ j, overlapSq (u i) (v j) * profile E.beta Λ ε (E.energy i) (e j))

end
end MLJ
