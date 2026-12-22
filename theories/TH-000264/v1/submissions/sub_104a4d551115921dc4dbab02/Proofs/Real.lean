import Proofs.Basic

/-!
# Real-orbital specialization and the complex embedding

The card states the 2-RDM separately for real and complex spin orbitals.  The
real formula is the `conj = id` specialization of the complex one.  This module
records that specialization (`gamma1_complexOfReal`, `gamma2_complexOfReal`)
and derives the real factorization, exchange antisymmetry, Hermiticity, diagonal
pair density, and pair-density nonnegativity from the complex identities.

卡片分别给出实与复自旋轨道的 2-RDM。实公式是复公式在共轭为恒等时的特化。
本模块记录该特化（`gamma1_complexOfReal`、`gamma2_complexOfReal`），并由复恒等式
推出实情形的分解、交换反对称性、厄米性、对角电子对密度以及电子对密度非负性。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM2

variable {X : Type*} {N : ℕ}

/-- The complex 1-RDM of embedded real orbitals is the coercion of the real
1-RDM. -/
theorem gamma1_complexOfReal (φ : Fin N → X → ℝ) (r r' : X) :
    gamma1 (complexOfReal φ) r r' = (realGamma1 φ r r' : ℂ) := by
  unfold gamma1 realGamma1 complexOfReal
  simp [Complex.conj_ofReal]

/-- The complex 2-RDM of embedded real orbitals is the coercion of the real
2-RDM. -/
theorem gamma2_complexOfReal (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) :
    gamma2 (complexOfReal φ) r1 r2 r1' r2' =
      (realGamma2 φ r1 r2 r1' r2' : ℂ) := by
  unfold gamma2 realGamma2 complexOfReal
  simp [Complex.conj_ofReal]

/-- Factorization of the real 2-RDM into products of the real 1-RDM. -/
theorem realGamma2_eq_factor (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) :
    realGamma2 φ r1 r2 r1' r2' =
      realGamma1 φ r1' r1 * realGamma1 φ r2' r2 -
        realGamma1 φ r1' r2 * realGamma1 φ r2' r1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [← gamma2_complexOfReal]
  rw [← gamma1_complexOfReal, ← gamma1_complexOfReal, ← gamma1_complexOfReal,
    ← gamma1_complexOfReal]
  exact gamma2_eq_factor (complexOfReal φ) r1 r2 r1' r2'

/-- Exchange antisymmetry of the real 2-RDM. -/
theorem realGamma2_antisymm (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) :
    realGamma2 φ r1 r2 r1' r2' = - realGamma2 φ r2 r1 r1' r2' := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg]
  rw [← gamma2_complexOfReal, ← gamma2_complexOfReal]
  exact gamma2_antisymm (complexOfReal φ) r1 r2 r1' r2'

/-- Real Hermiticity: for real orbitals the kernel is symmetric under swapping
the primed and unprimed argument pairs. -/
theorem realGamma2_hermitian (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) :
    realGamma2 φ r1 r2 r1' r2' = realGamma2 φ r1' r2' r1 r2 := by
  apply Complex.ofReal_injective
  rw [← gamma2_complexOfReal, ← gamma2_complexOfReal]
  rw [gamma2_hermitian (complexOfReal φ) r1 r2 r1' r2']
  rw [gamma2_complexOfReal]
  simp

/-- The complex density of embedded real orbitals is the real density. -/
theorem density_complexOfReal (φ : Fin N → X → ℝ) (r : X) :
    density (complexOfReal φ) r = realDensity φ r := by
  unfold density realDensity complexOfReal
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- The complex pair density of embedded real orbitals is the real pair density. -/
theorem pairDensity_complexOfReal (φ : Fin N → X → ℝ) (r1 r2 : X) :
    pairDensity (complexOfReal φ) r1 r2 = realPairDensity φ r1 r2 := by
  unfold pairDensity realPairDensity
  rw [density_complexOfReal, density_complexOfReal, gamma1_complexOfReal]
  simp

/-- The diagonal of the real 2-RDM equals the real pair density. -/
theorem realGamma2_diagonal (φ : Fin N → X → ℝ) (r1 r2 : X) :
    realGamma2 φ r1 r2 r1 r2 = realPairDensity φ r1 r2 := by
  apply Complex.ofReal_injective
  rw [← gamma2_complexOfReal]
  rw [gamma2_diagonal (complexOfReal φ) r1 r2]
  rw [pairDensity_complexOfReal]

/-- Pointwise nonnegativity of the real diagonal pair density. -/
theorem realPairDensity_nonneg (φ : Fin N → X → ℝ) (r1 r2 : X) :
    0 ≤ realPairDensity φ r1 r2 := by
  rw [← pairDensity_complexOfReal]
  exact pairDensity_nonneg (complexOfReal φ) r1 r2

end RDM2
