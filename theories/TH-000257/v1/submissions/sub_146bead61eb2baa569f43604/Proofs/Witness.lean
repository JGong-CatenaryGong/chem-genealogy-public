import Statements
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses and nontriviality checks (TH-000257, RDM2)

This module supplies concrete instances showing that the hypotheses of the
main theorems are satisfiable and that the conclusions are non-vacuous.

* The finite configuration-space witness on `Fin 4 × Fin 4 × Unit` with
  `N = 2` has a nonzero antisymmetric, normalized wavefunction; its pair
  density satisfies the trace identity `∫∫ γ₂ = 2` and is nonzero at a
  configuration while vanishing on the diagonal (Pauli hole).
* The one-particle basis witness is the nonorthonormal basis
  `χ₀ = 2 e₀` of the one-dimensional space; its overlap is `4` and its dual
  basis vector is `(1/2) e₀`.  The induced two-particle product basis has
  norm squared `16`, its dual has norm squared `1/16`, and the concrete
  contraction identity holds.

中文摘要：本模块给出主定理假设的可满足性与结论非平凡性的具体见证：有限配置
空间上的归一化反对称波函数满足 `∫∫ γ₂ = 2`，并在对角线上为零；一维非正交
基 `χ₀ = 2 e₀` 的重叠为 4、对偶基为 `(1/2) e₀`，验证有限基收缩公式。
-/

namespace RDM2

open MeasureTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate TensorProduct
open Complex Module

noncomputable section

/-! ## A finite configuration-space witness -/

/-- A normalized, pair-exchange antisymmetric two-electron wavefunction on
four discrete positions and one auxiliary coordinate.  The nonzero components
are `(0,1)`, `(1,0)`, `(2,3)`, `(3,2)` with amplitudes `1/2, -1/2, 1/2, -1/2`. -/
noncomputable def witnessPsi (p : (Fin 4 × Fin 4) × Unit) : ℂ :=
  if p.1 = (0, 1) then (1 : ℂ) / 2
  else if p.1 = (1, 0) then -((1 : ℂ) / 2)
  else if p.1 = (2, 3) then (1 : ℂ) / 2
  else if p.1 = (3, 2) then -((1 : ℂ) / 2)
  else 0

/-- The finite witness is integrable for the product counting measure. -/
theorem witnessPsi_integrable :
    Integrable (fun p : (Fin 4 × Fin 4) × Unit => Complex.normSq (witnessPsi p))
      ((Measure.count.prod Measure.count).prod Measure.count) := by
  apply Integrable.of_finite

/-- The product counting measure of a singleton is `1`. -/
lemma witness_product_count_singleton (x : (Fin 4 × Fin 4) × Unit) :
    (((Measure.count.prod Measure.count).prod Measure.count).real {x}) = 1 := by
  rcases x with ⟨⟨a, b⟩, u⟩
  rw [show {((a, b), u)} = ({a} ×ˢ {b}) ×ˢ {u} by simp]
  rw [MeasureTheory.measureReal_prod_prod, MeasureTheory.measureReal_prod_prod]
  simp

/-- The finite witness is L²-normalized. -/
theorem witnessPsi_normalized :
    (∫ p : (Fin 4 × Fin 4) × Unit, Complex.normSq (witnessPsi p)
      ∂((Measure.count.prod Measure.count).prod Measure.count)) = 1 := by
  rw [integral_fintype (Integrable.of_finite
    (μ := ((Measure.count.prod Measure.count).prod Measure.count)))]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, smul_eq_mul,
    witness_product_count_singleton, one_mul]
  simp [Fin.sum_univ_four, witnessPsi]
  norm_num

/-- The finite witness is antisymmetric under exchange of the two electron
coordinates. -/
theorem witnessPsi_antisymmetric : PairExchangeAntisymmetric witnessPsi := by
  intro x x' y
  fin_cases x <;> fin_cases x' <;> simp [witnessPsi]

/-- Concrete instance of the main trace-normalization theorem:
`∫∫ γ₂ = 2`. -/
theorem witnessPsi_pairDensity_trace :
    (∫ a : Fin 4 × Fin 4, pairDensity (Measure.count : Measure Unit) 2 witnessPsi a
      ∂((Measure.count : Measure (Fin 4)).prod Measure.count)) = (2 : ℝ) := by
  have h := pairDensity_trace
    (μ := (Measure.count : Measure (Fin 4))) (ν := (Measure.count : Measure Unit))
    (N := 2) (by norm_num) witnessPsi witnessPsi_integrable witnessPsi_normalized
  simpa using h

/-- The witness pair density is nonzero at `(0,1)`. -/
theorem witnessPsi_pairDensity_at_01 :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi ((0, 1) : Fin 4 × Fin 4) =
      (1 : ℝ) / 2 := by
  simp [pairDensity, witnessPsi]

/-- The witness pair density vanishes at electron coalescence `(0,0)`. -/
theorem witnessPsi_pairDensity_at_00 :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi ((0, 0) : Fin 4 × Fin 4) = 0 := by
  simp [pairDensity, witnessPsi]

/-- The witness pair density is not identically zero. -/
theorem witnessPsi_pairDensity_nonzero :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi ((0, 1) : Fin 4 × Fin 4) ≠ 0 := by
  rw [witnessPsi_pairDensity_at_01]
  norm_num

/-- The antisymmetry theorem `pairDensity_diag_eq_zero_of_antisymm` applies to
the finite witness. -/
theorem witnessPsi_pairDensity_diag_zero (x : Fin 4) :
    pairDensity (Measure.count : Measure Unit) 2 witnessPsi (x, x) = 0 :=
  pairDensity_diag_eq_zero_of_antisymm (Measure.count : Measure Unit) 2 witnessPsi
    witnessPsi_antisymmetric x

/-! ## A nonorthonormal one-particle basis witness -/

/-- The scalar `2` as a unit of `ℂ`. -/
noncomputable def witnessUnit : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

/-- The standard orthonormal basis of the one-dimensional complex Euclidean
space. -/
noncomputable def stdBasis1 : Basis (Fin 1) ℂ (OneParticleSpace 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis

/-- The nonorthonormal basis `χ₀ = 2 e₀`. -/
noncomputable def witnessBasis : Basis (Fin 1) ℂ (OneParticleSpace 1) :=
  stdBasis1.unitsSMul (fun _ => witnessUnit)

/-- The concrete value `χ₀ = 2 e₀`. -/
lemma witnessBasis_apply_zero : witnessBasis 0 = (2 : ℂ) • stdBasis1 0 := by
  simp [witnessBasis, witnessUnit, Basis.unitsSMul_apply]

lemma stdBasis1_apply_zero :
    stdBasis1 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := by
  simp [stdBasis1, EuclideanSpace.basisFun_apply]

/-- The overlap matrix of the witness basis has entry `4`. -/
lemma witness_overlap_00 : (overlap 1 witnessBasis) 0 0 = 4 := by
  unfold overlap
  rw [Matrix.gram_apply]
  rw [witnessBasis_apply_zero, stdBasis1_apply_zero]
  simp only [inner_smul_left, inner_smul_right]
  rw [EuclideanSpace.inner_single_left]
  simp
  norm_num [map_ofNat]

/-- The inverse overlap matrix has entry `1/4`. -/
lemma witness_overlapInv_00 : (overlapInv 1 witnessBasis) 0 0 = (1 : ℂ) / 4 := by
  have hA : (overlap 1 witnessBasis) = Matrix.of (fun (_ _ : Fin 1) => (4 : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simpa using witness_overlap_00
  have hAB : (Matrix.of (fun (_ _ : Fin 1) => (4 : ℂ))) *
      Matrix.of (fun (_ _ : Fin 1) => (1 : ℂ) / 4) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have hinv : (Matrix.of (fun (_ _ : Fin 1) => (4 : ℂ)))⁻¹ =
      Matrix.of (fun (_ _ : Fin 1) => (1 : ℂ) / 4) :=
    Matrix.inv_eq_right_inv hAB
  unfold overlapInv
  rw [hA, hinv]
  simp

/-- The dual basis vector of the witness basis is `(1/2) e₀`. -/
lemma witness_dualBasisVec_zero :
    dualBasisVec 1 witnessBasis 0 = ((1 : ℂ) / 2) • stdBasis1 0 := by
  rw [dualBasisVec_eq_sInv_sum]
  simp only [Fin.sum_univ_one]
  rw [witness_overlapInv_00, witnessBasis_apply_zero, stdBasis1_apply_zero]
  simp [smul_smul]
  norm_num

/-- The witness dual basis vector is biorthogonal to the witness basis. -/
lemma witness_dualBasisVec_biorth :
    ⟪dualBasisVec 1 witnessBasis 0, witnessBasis 0⟫_ℂ = 1 := by
  rw [dualBasisVec_biorth]
  simp

/-- The witness basis is not orthonormal: `‖χ₀‖² = 4`. -/
lemma witnessBasis_norm_sq : ⟪witnessBasis 0, witnessBasis 0⟫_ℂ = 4 := by
  have h := witness_overlap_00
  unfold overlap at h
  rw [Matrix.gram_apply] at h
  exact h

/-- The witness dual basis vector has norm squared `1/4`. -/
lemma witness_dualBasisVec_norm_sq :
    ⟪dualBasisVec 1 witnessBasis 0, dualBasisVec 1 witnessBasis 0⟫_ℂ =
      (1 : ℂ) / 4 := by
  rw [witness_dualBasisVec_zero]
  simp only [inner_smul_left, inner_smul_right]
  have h1 : ⟪stdBasis1 0, stdBasis1 0⟫_ℂ = 1 := by
    rw [stdBasis1_apply_zero, EuclideanSpace.inner_single_left]
    simp
  rw [h1]
  norm_num [map_ofNat]

/-- The product basis vector has norm squared `16`. -/
lemma witness_twoBasis_00_norm_sq :
    ⟪twoBasis 1 witnessBasis (0, 0), twoBasis 1 witnessBasis (0, 0)⟫_ℂ = 16 := by
  rw [twoBasis, Basis.tensorProduct_apply, TensorProduct.inner_tmul, witnessBasis_norm_sq]
  norm_num

/-- The dual product basis vector has norm squared `1/16`. -/
lemma witness_dualProductBasisVec_00_norm_sq :
    ⟪dualProductBasisVec 1 witnessBasis (0, 0),
      dualProductBasisVec 1 witnessBasis (0, 0)⟫_ℂ = (1 : ℂ) / 16 := by
  rw [dualProductBasisVec, TensorProduct.inner_tmul, witness_dualBasisVec_norm_sq]
  norm_num

/-- The dual product basis is biorthogonal to the product basis. -/
lemma witness_dualProductBasisVec_biorth :
    ⟪dualProductBasisVec 1 witnessBasis (0, 0),
      twoBasis 1 witnessBasis (0, 0)⟫_ℂ = 1 := by
  rw [dualProductBasisVec_biorth]
  simp

/-- The coefficient in the one-term contraction of the rank-one operator is
`256 = 16 · 16`. -/
lemma witness_contraction_coefficient :
    ⟪twoBasis 1 witnessBasis (0, 0),
      rankOne (twoBasis 1 witnessBasis (0, 0)) (twoBasis 1 witnessBasis (0, 0))
        (twoBasis 1 witnessBasis (0, 0))⟫_ℂ = 256 := by
  rw [rankOne_apply, inner_smul_right, witness_twoBasis_00_norm_sq]
  norm_num

/-- Concrete instance of the finite-basis contraction theorem on the
one-dimensional nonorthonormal basis. -/
theorem witness_twoRDM_basis_expansion :
    rankOne (twoBasis 1 witnessBasis (0, 0)) (twoBasis 1 witnessBasis (0, 0)) =
      (256 : ℂ) • rankOne (dualProductBasisVec 1 witnessBasis (0, 0))
        (dualProductBasisVec 1 witnessBasis (0, 0)) := by
  have h := twoRDM_basis_expansion 1 witnessBasis
    (rankOne (twoBasis 1 witnessBasis (0, 0)) (twoBasis 1 witnessBasis (0, 0)))
  rw [← Finset.univ_product_univ, Finset.sum_product] at h
  simp only [Fintype.sum_unique] at h
  rw [Finset.sum_product] at h
  simp only [Fintype.sum_unique] at h
  simp only [Fin.default_eq_zero] at h
  rw [witness_contraction_coefficient] at h
  simpa using h

end

end RDM2
