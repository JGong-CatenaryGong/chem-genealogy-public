import ChemLean.Kernel.Spectral
import Mathlib.LinearAlgebra.Basis.Defs

namespace CONFINT
open ChemLean.Kernel
variable {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]

noncomputable def expand (det : ι → V) (coeff : ι → K) : V :=
  ∑ idx, coeff idx • det idx

noncomputable def entry (basis : Module.Basis ι K V) (ham : V →ₗ[K] V) (row col : ι) : K :=
  basis.equivFun (ham (basis col)) row

def EigenEnergy (ham : V →ₗ[K] V) (energy : K) : Prop :=
  ∃ state : V, state ≠ 0 ∧ ham state = energy • state

def CIRoot (mat : ι → ι → K) (energy : K) : Prop :=
  ∃ coeff : ι → K, coeff ≠ 0 ∧ ∀ row, (∑ col, coeff col * mat row col) = energy * coeff row

def truncation (rank : ι → ℕ) (cutoff : ℕ) : Finset ι :=
  Finset.univ.filter (fun idx => rank idx ≤ cutoff)

def excitationRank {orb : Type*} [DecidableEq orb] (ref det : Finset orb) : ℕ :=
  (ref \ det).card

noncomputable def correlation (exactEnergy hf : Quantity Dimension.energy) := exactEnergy - hf

end CONFINT
