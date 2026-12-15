import Definitions
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Statements and proofs for the linear-response TDDFT Casida reduction

The file proves:

* the block equivalence between the Casida eigenproblem and
  `(A + B) U = ω V`, `(A - B) V = ω U` (with `U = X + Y`, `V = X - Y`);
* the canonical positive square root `S = (A - B)^{1/2}` and the positive
  definiteness of the Hermitian reduced matrix `S (A + B) S`;
* the equivalence between nonzero-`ω` Casida eigenpairs and the Hermitian
  problem `S (A + B) S Z = ω² Z`, together with the reconstruction of `Y`;
* positivity of `ω²` for nonzero excitation amplitudes, and the Tamm–Dancoff
  limit `B = 0`, where the problem reduces to `A X = ω X`;
* non-Hermiticity of the Casida matrix when `B ≠ 0`;
* the literal square-root transformation of the Theory Card under the extra
  assumption that `A` and `B` commute.

The extra hypothesis `(A + B).PosDef` is used for the positive definiteness of
the reduced matrix and for the positivity of `ω²`; the algebraic equivalence
itself only needs `(A - B).PosDef` and is stated in the component lemmas.
-/

open scoped MatrixOrder
open Matrix

namespace TDDFT

noncomputable section

variable {N : ℕ}


lemma casidaMatrix_mulVec (A B : Mat N) (X Y : Fin N → ℝ) :
    casidaMatrix A B *ᵥ casidaVector X Y =
      Sum.elim (A *ᵥ X + B *ᵥ Y) ((-B) *ᵥ X + (-A) *ᵥ Y) := by
  simp [casidaMatrix, casidaVector, Matrix.fromBlocks_mulVec]

lemma casidaEigen_iff_components (A B : Mat N) (X Y : Fin N → ℝ) (ω : ℝ) :
    casidaEigen A B X Y ω ↔
      A *ᵥ X + B *ᵥ Y = ω • X ∧ (-B) *ᵥ X + (-A) *ᵥ Y = ω • Y := by
  rw [casidaEigen, casidaMatrix_mulVec]
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (Sum.inl i)
      simpa [casidaVector] using hi
    · funext i
      have hi := congrFun h (Sum.inr i)
      simpa [casidaVector] using hi
  · rintro ⟨h1, h2⟩
    funext i
    cases i with
    | inl i => simpa [casidaVector] using congrFun h1 i
    | inr i => simpa [casidaVector] using congrFun h2 i

lemma casidaEigen_iff_block (A B : Mat N) (X Y : Fin N → ℝ) (ω : ℝ) :
    casidaEigen A B X Y ω ↔ casidaBlockEigen A B (X + Y) (X - Y) ω := by
  rw [casidaEigen_iff_components]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : B *ᵥ X + A *ᵥ Y = (-ω) • Y := by
      have h := h2
      simp only [Matrix.neg_mulVec] at h
      have hneg : -(B *ᵥ X + A *ᵥ Y) = ω • Y := by
        rw [neg_add]
        exact h
      calc
        B *ᵥ X + A *ᵥ Y = -(-(B *ᵥ X + A *ᵥ Y)) := by simp
        _ = -(ω • Y) := by rw [hneg]
        _ = (-ω) • Y := by simp
    constructor
    · calc
        (A + B) *ᵥ (X + Y) = (A *ᵥ X + B *ᵥ Y) + (B *ᵥ X + A *ᵥ Y) := by
          simp only [add_mulVec, mulVec_add]
          abel
        _ = ω • X + (-ω) • Y := by rw [h1, h2']
        _ = ω • (X - Y) := by
          module
    · calc
        (A - B) *ᵥ (X - Y) = (A *ᵥ X + B *ᵥ Y) - (B *ᵥ X + A *ᵥ Y) := by
          simp only [sub_eq_add_neg, add_mulVec, mulVec_add, mulVec_neg, neg_mulVec]
          abel
        _ = ω • X - (-ω) • Y := by rw [h1, h2']
        _ = ω • (X + Y) := by
          module
  · rintro ⟨hplus, hminus⟩
    constructor
    · -- AX+BY = ωX
      have h2 : (2 : ℝ) • (A *ᵥ X + B *ᵥ Y) = (2 : ℝ) • (ω • X) := by
        calc
          (2 : ℝ) • (A *ᵥ X + B *ᵥ Y)
              = (A + B) *ᵥ (X + Y) + (A - B) *ᵥ (X - Y) := by
                simp only [two_smul, add_mulVec, mulVec_add, sub_eq_add_neg,
                  mulVec_neg, neg_mulVec]
                abel
          _ = ω • (X - Y) + ω • (X + Y) := by rw [hplus, hminus]
          _ = (2 : ℝ) • (ω • X) := by
                module
      have h : A *ᵥ X + B *ᵥ Y = ω • X := by
        have := congrArg (fun w => (2 : ℝ)⁻¹ • w) h2
        simpa using this
      exact h
    · -- -BX - AY = ωY
      have h2 : (2 : ℝ) • ((-B) *ᵥ X + (-A) *ᵥ Y) = (2 : ℝ) • (ω • Y) := by
        calc
          (2 : ℝ) • ((-B) *ᵥ X + (-A) *ᵥ Y)
              = -((A + B) *ᵥ (X + Y)) + (A - B) *ᵥ (X - Y) := by
                simp only [two_smul, add_mulVec, mulVec_add, sub_eq_add_neg,
                  mulVec_neg, neg_mulVec, neg_add]
                abel
          _ = -(ω • (X - Y)) + ω • (X + Y) := by rw [hplus, hminus]
          _ = (2 : ℝ) • (ω • Y) := by
                module
      have h : (-B) *ᵥ X + (-A) *ᵥ Y = ω • Y := by
        have := congrArg (fun w => (2 : ℝ)⁻¹ • w) h2
        simpa using this
      exact h

lemma sqrtMat_isHermitian (M : Mat N) : (sqrtMat M).IsHermitian := by
  have hnonneg : 0 ≤ sqrtMat M := CFC.sqrt_nonneg M
  exact (Matrix.nonneg_iff_posSemidef.mp hnonneg).isHermitian

lemma sqrtMat_posDef (M : Mat N) (hM : M.PosDef) : (sqrtMat M).PosDef := by
  exact Matrix.isStrictlyPositive_iff_posDef.mp (hM.isStrictlyPositive.sqrt)

lemma sqrtMat_sq (M : Mat N) (hM : M.PosDef) : sqrtMat M * sqrtMat M = M := by
  exact CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg

lemma sqrtMat_isUnit (M : Mat N) (hM : M.PosDef) : IsUnit (sqrtMat M) := by
  exact CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hM.isStrictlyPositive

lemma sqrtMat_inv_mul (M : Mat N) (hM : M.PosDef) : (sqrtMat M)⁻¹ * sqrtMat M = 1 := by
  have hunit : IsUnit (sqrtMat M).det := (Matrix.isUnit_iff_isUnit_det (A := sqrtMat M)).mp (sqrtMat_isUnit M hM)
  exact Matrix.nonsing_inv_mul (sqrtMat M) hunit

lemma sqrtMat_mul_inv (M : Mat N) (hM : M.PosDef) : sqrtMat M * (sqrtMat M)⁻¹ = 1 := by
  have hunit : IsUnit (sqrtMat M).det := (Matrix.isUnit_iff_isUnit_det (A := sqrtMat M)).mp (sqrtMat_isUnit M hM)
  exact Matrix.mul_nonsing_inv (sqrtMat M) hunit

lemma sqrtMat_inv_mulVec (M : Mat N) (hM : M.PosDef) (Z : Fin N → ℝ) :
    (sqrtMat M)⁻¹ *ᵥ (sqrtMat M *ᵥ Z) = Z := by
  rw [Matrix.mulVec_mulVec, sqrtMat_inv_mul M hM, Matrix.one_mulVec]

lemma sqrtMat_mul_inv_mulVec (M : Mat N) (hM : M.PosDef) (Z : Fin N → ℝ) :
    sqrtMat M *ᵥ ((sqrtMat M)⁻¹ *ᵥ Z) = Z := by
  rw [Matrix.mulVec_mulVec, sqrtMat_mul_inv M hM, Matrix.one_mulVec]

lemma reducedMatrix_posDef (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef) :
    (reducedMatrix A B).PosDef := by
  have hSinj : Function.Injective (sqrtMat (A - B)).mulVec :=
    (sqrtMat_posDef (A - B) hAm).mulVec_injective
  have h := hAp.conjTranspose_mul_mul_same hSinj
  have hHerm : (sqrtMat (A - B)).IsHermitian := sqrtMat_isHermitian (A - B)
  simpa [reducedMatrix, hHerm.isSymm.eq] using h

/-- The Hermitian reduced matrix is Hermitian (in particular, it has real
eigenvalues).  This is the Hermitian part of the card's reduction. -/
lemma reducedMatrix_isHermitian (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef) :
    (reducedMatrix A B).IsHermitian :=
  (reducedMatrix_posDef A B hAp hAm).isHermitian

lemma casidaEigen_neg {A B : Mat N} {X Y : Fin N → ℝ} {ω : ℝ}
    (h : casidaEigen A B X Y ω) : casidaEigen A B Y X (-ω) := by
  rw [casidaEigen_iff_components] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · -- A Y + B X = (-ω) Y
    have h2' : B *ᵥ X + A *ᵥ Y = (-ω) • Y := by
      have h := h2
      simp only [Matrix.neg_mulVec] at h
      have hneg : -(B *ᵥ X + A *ᵥ Y) = ω • Y := by
        rw [neg_add]
        exact h
      calc
        B *ᵥ X + A *ᵥ Y = -(-(B *ᵥ X + A *ᵥ Y)) := by simp
        _ = -(ω • Y) := by rw [hneg]
        _ = (-ω) • Y := by module
    calc
      A *ᵥ Y + B *ᵥ X = B *ᵥ X + A *ᵥ Y := by abel
      _ = (-ω) • Y := h2'
  · -- (-B) Y + (-A) X = (-ω) X
    have h1' : B *ᵥ Y + A *ᵥ X = ω • X := by
      have h := h1
      rw [add_comm] at h
      exact h
    calc
      (-B) *ᵥ Y + (-A) *ᵥ X = -(B *ᵥ Y + A *ᵥ X) := by
        simp only [Matrix.neg_mulVec, neg_add]
      _ = -(ω • X) := by rw [h1']
      _ = (-ω) • X := by module

lemma block_reduced_aux (A B : Mat N) (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (h : casidaEigen A B X Y ω) :
    reducedEigen A B (hermitianReductionMap A B X Y) ω := by
  rw [casidaEigen_iff_block] at h
  obtain ⟨hplus, hminus⟩ := h
  set U : Fin N → ℝ := X + Y
  set V : Fin N → ℝ := X - Y
  have hV : V = ω⁻¹ • ((A + B) *ᵥ U) := by
    rw [hplus]
    simp only [smul_smul]
    rw [inv_mul_cancel₀ hω, one_smul]
  have hsq : (A - B) *ᵥ ((A + B) *ᵥ U) = (ω ^ 2) • U := by
    have hm := hminus
    rw [hV, Matrix.mulVec_smul] at hm
    have hsm := congrArg (fun w => ω • w) hm
    simp only [smul_smul] at hsm
    rw [mul_inv_cancel₀ hω, one_smul] at hsm
    simpa [sq] using hsm
  set S : Mat N := sqrtMat (A - B) with hSdef
  have hS : S * S = A - B := by simpa [S] using sqrtMat_sq (A - B) hAm
  set Z : Fin N → ℝ := S⁻¹ *ᵥ U with hZdef
  have hUeq : S *ᵥ Z = U := by
    simpa [Z, S] using sqrtMat_mul_inv_mulVec (A - B) hAm U
  have hsqS : S *ᵥ ((A + B) *ᵥ U) = (ω ^ 2) • Z := by
    have h1 := hsq
    rw [← hS, ← Matrix.mulVec_mulVec] at h1
    have h2 := congrArg (fun w => S⁻¹ *ᵥ w) h1
    rw [hSdef] at h2
    rw [sqrtMat_inv_mulVec (A - B) hAm] at h2
    rw [Matrix.mulVec_smul] at h2
    simpa [Z, hZdef] using h2
  have hred : (S * (A + B) * S) *ᵥ Z = (ω ^ 2) • Z := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUeq]
    exact hsqS
  simpa [reducedEigen, reducedMatrix, hermitianReductionMap, S, Z, U, V] using hred

lemma reduced_implies_square_aux (A B : Mat N) (hAm : (A - B).PosDef)
    {Z U : Fin N → ℝ} {ω : ℝ}
    (hU : U = sqrtMat (A - B) *ᵥ Z)
    (h : reducedEigen A B Z ω) :
    (A - B) *ᵥ ((A + B) *ᵥ U) = (ω ^ 2) • U := by
  have hS : sqrtMat (A - B) * sqrtMat (A - B) = A - B := sqrtMat_sq (A - B) hAm
  have hH : (sqrtMat (A - B) * (A + B) * sqrtMat (A - B)) *ᵥ Z = (ω ^ 2) • Z := by
    simpa [reducedEigen, reducedMatrix] using h
  have hSU : sqrtMat (A - B) *ᵥ ((A + B) *ᵥ U) = (ω ^ 2) • Z := by
    have h1 := hH
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hU] at h1
    exact h1
  have h2 := congrArg (fun w => sqrtMat (A - B) *ᵥ w) hSU
  rw [Matrix.mulVec_mulVec, hS, Matrix.mulVec_smul, ← hU] at h2
  exact h2

lemma casidaEigen_reduced (A B : Mat N)
    (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (h : casidaEigen A B X Y ω) :
    reducedEigen A B (hermitianReductionMap A B X Y) ω ∧
      X - Y = ω⁻¹ • ((A + B) *ᵥ (X + Y)) := by
  have hred : reducedEigen A B (hermitianReductionMap A B X Y) ω :=
    block_reduced_aux A B hAm hω h
  rw [casidaEigen_iff_block] at h
  obtain ⟨hplus, hminus⟩ := h
  constructor
  · exact hred
  · -- V = ω⁻¹ (A+B) U
    have hU : hermitianReductionMap A B X Y = (sqrtMat (A - B))⁻¹ *ᵥ (X + Y) := rfl
    have hV : X - Y = ω⁻¹ • ((A + B) *ᵥ (X + Y)) := by
      rw [hplus]
      simp only [smul_smul]
      rw [inv_mul_cancel₀ hω, one_smul]
    exact hV

lemma casidaEigen_of_reduced (A B : Mat N)
    (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hred : reducedEigen A B (hermitianReductionMap A B X Y) ω)
    (hrec : X - Y = ω⁻¹ • ((A + B) *ᵥ (X + Y))) :
    casidaEigen A B X Y ω := by
  set U : Fin N → ℝ := X + Y
  set V : Fin N → ℝ := X - Y
  set Z : Fin N → ℝ := (sqrtMat (A - B))⁻¹ *ᵥ U
  have hUeq : U = sqrtMat (A - B) *ᵥ Z := by
    simpa [Z, U] using (sqrtMat_mul_inv_mulVec (A - B) hAm U).symm
  have hsq : (A - B) *ᵥ ((A + B) *ᵥ U) = (ω ^ 2) • U := by
    exact reduced_implies_square_aux A B hAm hUeq
      (by simpa [reducedEigen, hermitianReductionMap, Z, U] using hred)
  have hblockV : (A + B) *ᵥ U = ω • V := by
    rw [show V = ω⁻¹ • ((A + B) *ᵥ U) by simpa [U, V] using hrec]
    simp only [smul_smul]
    rw [mul_inv_cancel₀ hω, one_smul]
  have hblockU : (A - B) *ᵥ V = ω • U := by
    rw [show V = ω⁻¹ • ((A + B) *ᵥ U) by simpa [U, V] using hrec]
    rw [Matrix.mulVec_smul, hsq]
    simp only [smul_smul]
    have hcoef : ω⁻¹ * ω ^ 2 = ω := by
      field_simp [hω]
    rw [hcoef]
  rw [casidaEigen_iff_block]
  constructor
  · simpa [U, V] using hblockV
  · simpa [U, V] using hblockU

lemma casidaMatrix_isHermitian_iff (A B : Mat N)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (casidaMatrix A B).IsHermitian ↔ B = 0 := by
  constructor
  · intro hM
    have h := hM
    rw [casidaMatrix] at h
    change (fromBlocks A B (-B) (-A))ᴴ = fromBlocks A B (-B) (-A) at h
    rw [Matrix.fromBlocks_conjTranspose] at h
    simp only [hA.eq, hB.eq, Matrix.conjTranspose_neg] at h
    have hblocks := (Matrix.fromBlocks_inj.mp h)
    -- hblocks: A = A ∧ -B = B ∧ B = -B ∧ -A = -A
    have hneg : -B = B := hblocks.2.1
    have h2 : (2 : ℝ) • B = 0 := by
      have hzero : B + B = 0 := by
        calc B + B = -B + B := by rw [hneg]
          _ = 0 := neg_add_cancel B
      simpa [two_smul] using hzero
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro hB0
    subst hB0
    rw [casidaMatrix]
    change (fromBlocks A 0 (-0) (-A))ᴴ = fromBlocks A 0 (-0) (-A)
    rw [Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, neg_zero]
    apply Matrix.fromBlocks_inj.mpr
    exact ⟨hA.eq, rfl, rfl, by rw [hA.eq]⟩

lemma hermitian_of_posDef_combos (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef) :
    A.IsHermitian ∧ B.IsHermitian := by
  have hAeq : A = (2 : ℝ)⁻¹ • ((A + B) + (A - B)) := by
    module
  have hBeq : B = (2 : ℝ)⁻¹ • ((A + B) - (A - B)) := by
    module
  constructor
  · rw [hAeq]
    exact (hAp.isHermitian.add hAm.isHermitian).smul (by simp)
  · rw [hBeq]
    exact (hAp.isHermitian.sub hAm.isHermitian).smul (by simp)

lemma casidaMatrix_not_isHermitian_of_B_ne_zero (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef) (hB : B ≠ 0) :
    ¬ (casidaMatrix A B).IsHermitian := by
  have hherm := hermitian_of_posDef_combos A B hAp hAm
  intro hM
  exact hB ((casidaMatrix_isHermitian_iff A B hherm.1 hherm.2).mp hM)

lemma casidaEigen_zeroB_iff (A : Mat N) (X : Fin N → ℝ) (ω : ℝ) :
    casidaEigen A 0 X 0 ω ↔ A *ᵥ X = ω • X := by
  rw [casidaEigen_iff_components]
  constructor
  · intro h
    simpa using h.1
  · intro h
    constructor
    · simpa using h
    · simp

lemma tda_hermitian_pos (A : Mat N) (hA : A.PosDef)
    {X : Fin N → ℝ} (hX : X ≠ 0) {ω : ℝ}
    (h : casidaEigen A 0 X 0 ω) :
    A.IsHermitian ∧ 0 < ω := by
  have hAX : A *ᵥ X = ω • X := (casidaEigen_zeroB_iff A X ω).mp h
  constructor
  · exact hA.isHermitian
  · have hq : star X ⬝ᵥ (A *ᵥ X) = ω * (star X ⬝ᵥ X) := by
      rw [hAX, dotProduct_smul]
      simp [smul_eq_mul]
    have h1 : 0 < star X ⬝ᵥ (A *ᵥ X) := hA.dotProduct_mulVec_pos hX
    rw [hq] at h1
    have h2 : 0 < star X ⬝ᵥ X := (Matrix.dotProduct_self_star_pos_iff (v := X)).mpr hX
    exact pos_of_mul_pos_left h1 (le_of_lt h2)

lemma reducedEigen_sq_pos (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef)
    {Z : Fin N → ℝ} (hZ : Z ≠ 0) {ω : ℝ}
    (h : reducedEigen A B Z ω) : 0 < ω ^ 2 := by
  have hH : (reducedMatrix A B).PosDef := reducedMatrix_posDef A B hAp hAm
  have hHZ : (reducedMatrix A B) *ᵥ Z = (ω ^ 2) • Z := by
    simpa [reducedEigen] using h
  have hq : star Z ⬝ᵥ ((reducedMatrix A B) *ᵥ Z) = (ω ^ 2) * (star Z ⬝ᵥ Z) := by
    rw [hHZ, dotProduct_smul]
    simp [smul_eq_mul]
  have h1 : 0 < star Z ⬝ᵥ ((reducedMatrix A B) *ᵥ Z) := hH.dotProduct_mulVec_pos hZ
  rw [hq] at h1
  have h2 : 0 < star Z ⬝ᵥ Z := (Matrix.dotProduct_self_star_pos_iff (v := Z)).mpr hZ
  exact pos_of_mul_pos_left h1 (le_of_lt h2)

lemma reducedMatrix_eigenvalues_pos (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef) (i : Fin N) :
    0 < (reducedMatrix_posDef A B hAp hAm).isHermitian.eigenvalues i :=
  (reducedMatrix_posDef A B hAp hAm).eigenvalues_pos i

lemma comm_of_add_sub (A B : Mat N) (hcomm : A * B = B * A) :
    (A + B) * (A - B) = (A - B) * (A + B) := by
  have hL : (A + B) * (A - B) = A * A - B * B := by
    calc
      (A + B) * (A - B) = A * A - A * B + B * A - B * B := by noncomm_ring
      _ = A * A - B * B := by rw [hcomm]; noncomm_ring
  have hR : (A - B) * (A + B) = A * A - B * B := by
    calc
      (A - B) * (A + B) = A * A + A * B - B * A - B * B := by noncomm_ring
      _ = A * A - B * B := by rw [hcomm]; noncomm_ring
  rw [hL, hR]

lemma casida_literalReduction_of_commute (A B : Mat N)
    (hcomm : A * B = B * A) (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (h : casidaEigen A B X Y ω) :
    reducedEigen A B (sqrtMat (A - B) *ᵥ (X + Y)) ω := by
  rw [casidaEigen_iff_block] at h
  obtain ⟨hplus, hminus⟩ := h
  set U : Fin N → ℝ := X + Y
  set V : Fin N → ℝ := X - Y
  have hV : V = ω⁻¹ • ((A + B) *ᵥ U) := by
    rw [hplus]
    simp only [smul_smul]
    rw [inv_mul_cancel₀ hω, one_smul]
  have hsq : (A - B) *ᵥ ((A + B) *ᵥ U) = (ω ^ 2) • U := by
    have hm := hminus
    rw [hV, Matrix.mulVec_smul] at hm
    have hsm := congrArg (fun w => ω • w) hm
    simp only [smul_smul] at hsm
    rw [mul_inv_cancel₀ hω, one_smul] at hsm
    simpa [sq] using hsm
  set S : Mat N := sqrtMat (A - B) with hSdef
  have hS : S * S = A - B := by simpa [S] using sqrtMat_sq (A - B) hAm
  set Z : Fin N → ℝ := S *ᵥ U with hZdef
  have hinner : S *ᵥ (S *ᵥ U) = (A - B) *ᵥ U := by
    rw [Matrix.mulVec_mulVec, hS]
  have hcommAB : (A + B) * (A - B) = (A - B) * (A + B) :=
    comm_of_add_sub A B hcomm
  have hin2 : (A + B) *ᵥ ((A - B) *ᵥ U) = (A - B) *ᵥ ((A + B) *ᵥ U) := by
    rw [Matrix.mulVec_mulVec, hcommAB, ← Matrix.mulVec_mulVec]
  have hH : (S * (A + B) * S) *ᵥ Z = (ω ^ 2) • Z := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [show S *ᵥ Z = S *ᵥ (S *ᵥ U) by rw [hZdef]]
    rw [hinner, hin2, hsq, Matrix.mulVec_smul]
  simpa [reducedEigen, reducedMatrix, S, Z] using hH

lemma casidaEigen_omega_ne_zero (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ}
    (h : casidaEigen A B X Y ω) (hXY : X ≠ 0 ∨ Y ≠ 0) : ω ≠ 0 := by
  intro hω
  rw [casidaEigen_iff_block] at h
  obtain ⟨hplus, hminus⟩ := h
  have hplus0 : (A + B) *ᵥ (X + Y) = 0 := by simpa [hω] using hplus
  have hminus0 : (A - B) *ᵥ (X - Y) = 0 := by simpa [hω] using hminus
  have hU : X + Y = 0 := by
    apply hAp.mulVec_injective
    simpa using hplus0
  have hV : X - Y = 0 := by
    apply hAm.mulVec_injective
    simpa using hminus0
  have hX : X = 0 := by
    have : X = (2 : ℝ)⁻¹ • ((X + Y) + (X - Y)) := by module
    rw [this, hU, hV]
    simp
  have hY : Y = 0 := by
    have : Y = (2 : ℝ)⁻¹ • ((X + Y) - (X - Y)) := by module
    rw [this, hU, hV]
    simp
  rcases hXY with hX0 | hY0
  · exact hX0 hX
  · exact hY0 hY

lemma casidaEigen_sq_pos (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ}
    (h : casidaEigen A B X Y ω) (hXY : X ≠ 0 ∨ Y ≠ 0) : 0 < ω ^ 2 := by
  have hω : ω ≠ 0 := casidaEigen_omega_ne_zero A B hAp hAm h hXY
  have hred : reducedEigen A B (hermitianReductionMap A B X Y) ω :=
    (casidaEigen_reduced A B hAm hω h).1
  have hZ : hermitianReductionMap A B X Y ≠ 0 := by
    intro hZ0
    have hUeq : sqrtMat (A - B) *ᵥ (hermitianReductionMap A B X Y) = X + Y := by
      simpa [hermitianReductionMap] using
        sqrtMat_mul_inv_mulVec (A - B) hAm (X + Y)
    have hU : X + Y = 0 := by
      rw [hZ0, Matrix.mulVec_zero] at hUeq
      exact hUeq.symm
    have hV : X - Y = 0 := by
      have hrec := (casidaEigen_reduced A B hAm hω h).2
      rw [hrec, hU]
      simp
    have hX : X = 0 := by
      have : X = (2 : ℝ)⁻¹ • ((X + Y) + (X - Y)) := by module
      rw [this, hU, hV]
      simp
    have hY : Y = 0 := by
      have : Y = (2 : ℝ)⁻¹ • ((X + Y) - (X - Y)) := by module
      rw [this, hU, hV]
      simp
    rcases hXY with hX0 | hY0
    · exact hX0 hX
    · exact hY0 hY
  exact reducedEigen_sq_pos A B hAp hAm hZ hred

theorem casida_hermitianReduction (A B : Mat N)
    (hAp : (A + B).PosDef) (hAm : (A - B).PosDef)
    {X Y : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0) :
    (casidaEigen A B X Y ω ↔
        reducedEigen A B (hermitianReductionMap A B X Y) ω ∧
          X - Y = ω⁻¹ • ((A + B) *ᵥ (X + Y))) ∧
      (reducedMatrix A B).PosDef := by
  constructor
  · constructor
    · intro h
      exact casidaEigen_reduced A B hAm hω h
    · rintro ⟨hred, hrec⟩
      exact casidaEigen_of_reduced A B hAm hω hred hrec
  · exact reducedMatrix_posDef A B hAp hAm

end

end TDDFT
