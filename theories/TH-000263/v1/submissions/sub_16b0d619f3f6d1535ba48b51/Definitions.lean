import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions for the single-determinant first-order reduced density matrix

The occupied spin orbitals are elements of a one-particle inner-product space `H`
over a real-or-complex scalar field `𝕜` (`RCLike 𝕜`).  A coordinate `x : X`
is evaluated by a linear functional `eval x : H →ₗ[𝕜] 𝕜`; thus
`φᵢ(x) = eval x (φᵢ)`.  This packages the card's formula
`γ₁(r₁,r₁') = ∑ᵢ φᵢ(r₁') φᵢ(r₁)` (real case) and
`γ₁(r₁,r₁') = ∑ᵢ φᵢ*(r₁') φᵢ(r₁)` (complex case) as one `star`-based definition,
because `star` is the identity on `ℝ` and complex conjugation on `ℂ`.
-/

open scoped BigOperators

namespace SDRDM1

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {X : Type*} {N : ℕ}

/-- Occupied-orbital data of a single Slater determinant.

`orbital : Fin N → H` lists the `N = N_occ` occupied spin orbitals.  The field
`eval : X → H →ₗ[𝕜] 𝕜` evaluates a spin orbital at a space-spin coordinate.  The
field `orthonormal` is the card's orthonormality condition. -/
structure DeterminantData (𝕜 H X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (N : ℕ) where
  orbital : Fin N → H
  eval : X → H →ₗ[𝕜] 𝕜
  orthonormal : ∀ i j : Fin N,
    inner 𝕜 (orbital i) (orbital j) = if i = j then (1 : 𝕜) else 0

namespace DeterminantData

variable (D : DeterminantData 𝕜 H X N)

/-- The value `φᵢ(x)` of occupied spin orbital `i` at coordinate `x`. -/
noncomputable def value (x : X) (i : Fin N) : 𝕜 :=
  D.eval x (D.orbital i)

/-- The first-order reduced density matrix kernel
`γ₁(x,y) = ∑ᵢ star(φᵢ(y)) * φᵢ(x)`, i.e. the card's real formula when
`𝕜 = ℝ` and its complex-conjugate formula when `𝕜 = ℂ`. -/
noncomputable def gamma (x y : X) : 𝕜 :=
  ∑ i : Fin N, star (D.value y i) * D.value x i

/-- The diagonal electron density `ρ(x) = ∑ᵢ |φᵢ(x)|²`. -/
noncomputable def density (x : X) : ℝ :=
  ∑ i : Fin N, ‖D.value x i‖ ^ 2

/-- The one-particle density operator `P = ∑ᵢ |φᵢ⟩⟨φᵢ|` built from the same
occupied orbitals; it is the operator-level counterpart of the kernel. -/
noncomputable def densityOperator : H →L[𝕜] H :=
  ∑ i : Fin N, InnerProductSpace.rankOne 𝕜 (D.orbital i) (D.orbital i)

/-- Spin-summed spatial kernel obtained from a space-spin coordinate type
`S × Γ`: the spin index is summed with the same spin on both arguments. -/
noncomputable def spinSummedGamma {S : Type*} {Γ : Type*} [Fintype Γ]
    (D : DeterminantData 𝕜 H (S × Γ) N) (s s' : S) : 𝕜 :=
  ∑ σ : Γ, D.gamma (s, σ) (s', σ)

end DeterminantData

/-- Convention record for the 1-RDM.  The card does not fix a numerical unit or
an energy reference state, so the record leaves the unit symbolic and states
only the diagonal-density convention. -/
def quantityConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "γ₁"
    unit := "symbolic; inverse volume in real-space coordinate normalization (for example bohr⁻³), dimensionless for discrete indices"
    reference := "diagonal equals the electron density; no energy reference state is assigned" }


section FunctionModel

/-- Pointwise realization of the kernel: given orbital functions `φ : Fin N → X → 𝕜`,
use the `N`-dimensional coefficient Euclidean space with its standard orthonormal
basis and define evaluation at `x` by the linear-combination map
`c ↦ ∑ᵢ φᵢ(x) cᵢ`.  This turns the card's pointwise occupied-orbital sum into an
instance of `DeterminantData`. -/
noncomputable def ofFunctions (φ : Fin N → X → 𝕜) :
    DeterminantData 𝕜 (EuclideanSpace 𝕜 (Fin N)) X N where
  orbital := fun i => EuclideanSpace.single i (1 : 𝕜)
  eval := fun x => ∑ i : Fin N, (φ i x) • (EuclideanSpace.projₗ i)
  orthonormal := by
    intro i j
    simpa using
      (orthonormal_iff_ite.mp
        (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin N)) i j)

/-- The evaluation of `ofFunctions φ` is the pointwise value `φᵢ(x)`. -/
theorem ofFunctions_value (φ : Fin N → X → 𝕜) (x : X) (i : Fin N) :
    (ofFunctions φ).value x i = φ i x := by
  simp [ofFunctions, DeterminantData.value, EuclideanSpace.projₗ,
    EuclideanSpace.single, PiLp.single_apply]

/-- On the function model the abstract kernel is exactly the card's pointwise
occupied-orbital sum. -/
theorem ofFunctions_gamma (φ : Fin N → X → 𝕜) (x y : X) :
    (ofFunctions φ).gamma x y = ∑ i : Fin N, star (φ i y) * φ i x := by
  simp [DeterminantData.gamma, ofFunctions_value]

end FunctionModel

end SDRDM1
