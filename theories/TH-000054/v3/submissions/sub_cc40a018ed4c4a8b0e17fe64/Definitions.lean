import ChemLean.Kernel.Dimensions
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LCAO
open ChemLean.Kernel

def expand {K X : Type*} [CommRing K] {n : ℕ} (φ : Fin n → X → K) (c : Fin n → K) (x : X) : K :=
  ∑ μ, c μ * φ μ x

def residual {K : Type*} [CommRing K] {n : ℕ} (H S : Fin n → Fin n → K) (E : K)
    (c : Fin n → K) (μ : Fin n) : K := ∑ ν, (H μ ν - E * S μ ν) * c ν

def Stationary {K : Type*} [CommRing K] {n : ℕ} (r : Fin n → K) : Prop :=
  ∀ w : Fin n → K, (∑ μ, w μ * r μ) = 0

inductive Kind where | bonding | antibonding | nonbonding deriving DecidableEq

def occupation (slots : Bool → Bool) : ℕ := (slots true).toNat + (slots false).toNat

def electrons {m : ℕ} (labels : Fin m → Kind) (slots : Fin m → Bool → Bool) (k : Kind) : ℕ :=
  ∑ i, if labels i = k then occupation (slots i) else 0

noncomputable def bondOrder (bonding antibonding : ℕ) : Quantity Dimension.dimensionless :=
  Quantity.ofReal (((bonding : ℝ) - antibonding) / 2)

end LCAO
