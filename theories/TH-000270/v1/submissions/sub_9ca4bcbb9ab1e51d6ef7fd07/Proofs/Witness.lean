import Proofs.Vacuum
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace WICK

/-- The one-mode annihilation operator in the 2-dimensional matrix model. -/
def matAnn : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The one-mode creation operator in the 2-dimensional matrix model. -/
def matCre : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

noncomputable instance : FermionCAR (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ) where
  ann := fun _ => matAnn
  cre := fun _ => matCre
  ann_ann := by
    intro i j
    fin_cases i
    fin_cases j
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matAnn, Matrix.mul_apply, Fin.sum_univ_two]
  cre_cre := by
    intro i j
    fin_cases i
    fin_cases j
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matCre, Matrix.mul_apply, Fin.sum_univ_two]
  ann_cre := by
    intro i j
    fin_cases i
    fin_cases j
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [matAnn, matCre, Matrix.mul_apply, Fin.sum_univ_two, kronDelta]

/-- The vacuum expectation functional of the 2-dimensional matrix model:
the `(0,0)` matrix entry. -/
noncomputable def matVacuumExpect : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun := fun M => M 0 0
  map_add' := by intro M N; simp [Matrix.add_apply]
  map_smul' := by intro c M; simp [Matrix.smul_apply]

noncomputable instance : FermionVacuum (Fin 1) (Matrix (Fin 2) (Fin 2) ℂ) where
  expect := matVacuumExpect
  expect_one := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
    simp
  expect_mul_ann := by
    intro i X
    fin_cases i
    change (X * matAnn) 0 0 = 0
    simp [Matrix.mul_apply, matAnn, Fin.sum_univ_two]
  expect_cre_mul := by
    intro i X
    fin_cases i
    change (matCre * X) 0 0 = 0
    simp [Matrix.mul_apply, matCre, Fin.sum_univ_two]

end WICK

namespace WICK

lemma matAnn_mul_matCre : matAnn * matCre = !![1, 0; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matAnn, matCre, Matrix.mul_apply, Fin.sum_univ_two]

lemma witness_vacuum_contraction :
    matVacuumExpect (matAnn * matCre) = 1 := by
  have h := expect_ann_cre (A := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1) 0
  change FermionVacuum.expect (Fin 1)
    (FermionCAR.ann (A := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1) *
      FermionCAR.cre (A := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)) = 1
  simpa [kronDelta] using h

lemma witness_cre_ann_zero :
    matVacuumExpect (matCre * matAnn) = 0 := by
  have h := FermionVacuum.expect_cre_mul (A := Matrix (Fin 2) (Fin 2) ℂ)
    (0 : Fin 1) matAnn
  change FermionVacuum.expect (Fin 1)
    (FermionCAR.cre (A := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1) * matAnn) = 0
  simpa using h

lemma witness_wick_pair :
    matVacuumExpect (wordOp (A := Matrix (Fin 2) (Fin 2) ℂ)
      [Gen.ann (0 : Fin 1), Gen.cre 0]) = 1 := by
  rw [wordOp_pair_eq]
  rw [map_add]
  have h1 : matVacuumExpect (normalOrderedProduct (A := Matrix (Fin 2) (Fin 2) ℂ)
      [Gen.ann (0 : Fin 1), Gen.cre 0]) = 0 := by
    change FermionVacuum.expect (Fin 1) (normalOrderedProduct (A := Matrix (Fin 2) (Fin 2) ℂ)
      [Gen.ann (0 : Fin 1), Gen.cre 0]) = 0
    apply expect_normalOrderedProduct_zero
    simp [normalWord, Gen.isCre, Gen.isAnn]
  have h2 : matVacuumExpect (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (contraction (Gen.ann (0 : Fin 1)) (Gen.cre 0))) = 1 := by
    change FermionVacuum.expect (Fin 1) (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (contraction (Gen.ann (0 : Fin 1)) (Gen.cre 0))) = 1
    rw [expect_algebraMap]
    simp [contraction, kronDelta]
  rw [h1, h2, zero_add]

lemma witness_odd_vacuum :
    matVacuumExpect (wordOp (A := Matrix (Fin 2) (Fin 2) ℂ)
      [Gen.ann (0 : Fin 1)]) = 0 := by
  have h := vacuum_wick_odd_proof (A := Matrix (Fin 2) (Fin 2) ℂ)
    [Gen.ann (0 : Fin 1)] (by norm_num : Odd (1 : ℕ))
  change FermionVacuum.expect (Fin 1) (wordOp (A := Matrix (Fin 2) (Fin 2) ℂ)
    [Gen.ann (0 : Fin 1)]) = 0
  simpa using h



end WICK
