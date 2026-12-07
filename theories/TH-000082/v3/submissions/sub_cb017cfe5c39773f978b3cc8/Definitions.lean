import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul

namespace EHT
open ChemLean.Kernel
noncomputable section
variable {a b V : Type*}

def overlap [NormedAddCommGroup V] [InnerProductSpace ℂ V] (χ : a → V) : Matrix a a ℂ :=
  fun μ ν => inner ℂ (χ μ) (χ ν)

def commonK : ℝ := 7 / 4

def hamiltonian [DecidableEq a] (I : a → Quantity Dimension.energy) (K : ℝ)
    (S : Matrix a a ℂ) : Matrix a a ℂ :=
  fun μ ν => if μ = ν then -(I μ).val else
    (K / 2 : ℝ) * (-(I μ).val + -(I ν).val : ℂ) * S μ ν

def valenceEnergy [Fintype b] (occ : b → ℕ) (E : b → Quantity Dimension.energy) :
    Quantity Dimension.energy := ⟨∑ i, (occ i : ℝ) * (E i).val⟩

end
end EHT
