import Statements
import Mathlib.Tactic.Positivity

/-!
# Concrete one-dimensional witnesses for the Casida reduction

This file records:

* a stable one-dimensional model with `A = 5/2`, `B = 3/2`, for which both
  `A + B = 4` and `A - B = 1` are positive definite and `(X, Y) = (3, -1)`
  is an explicit positive-frequency Casida eigenpair at `ω = 2`;
* the corresponding reduced matrix `H = S (A + B) S = 4` (since `A - B = 1`)
  and the reduced eigenpair at `ω² = 4`;
* an unstable one-dimensional model with `A = 1`, `B = 2`, for which
  `A + B = 3` is positive definite but `A - B = -1` is not; the Casida
  eigenproblem then has no nonzero real eigenpair, illustrating the imaginary
  frequencies of an unstable reference state;
* a concrete negative eigenvector of `A - B` in the unstable model.
-/

open scoped MatrixOrder
open Matrix

namespace TDDFT

noncomputable section

abbrev oneDMat (a : ℝ) : Mat 1 := a • (1 : Matrix (Fin 1) (Fin 1) ℝ)

def oneDVec (a : ℝ) : Fin 1 → ℝ := fun _ => a

lemma oneDMat_mulVec (a b : ℝ) :
    oneDMat a *ᵥ oneDVec b = oneDVec (a * b) := by
  ext i
  fin_cases i
  simp [oneDMat, oneDVec, Matrix.mulVec, dotProduct]

lemma oneDVec_add (a b : ℝ) : oneDVec a + oneDVec b = oneDVec (a + b) := by
  ext i
  fin_cases i
  simp [oneDVec]

lemma oneDVec_sub (a b : ℝ) : oneDVec a - oneDVec b = oneDVec (a - b) := by
  ext i
  fin_cases i
  simp [oneDVec]

lemma oneDVec_smul (r a : ℝ) : r • oneDVec a = oneDVec (r * a) := by
  ext i
  fin_cases i
  simp [oneDVec]

lemma oneDMat_add (a b : ℝ) : oneDMat a + oneDMat b = oneDMat (a + b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [oneDMat]

lemma oneDMat_sub (a b : ℝ) : oneDMat a - oneDMat b = oneDMat (a - b) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [oneDMat]

lemma oneDMat_posDef (a : ℝ) (ha : 0 < a) : (oneDMat a).PosDef := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h := h1.smul (a := a) ha
  simpa [oneDMat] using h

lemma oneDMat_not_posDef_of_nonpos (a : ℝ) (ha : a ≤ 0) : ¬ (oneDMat a).PosDef := by
  intro h
  have hdiag : 0 < (oneDMat a) 0 0 := h.diag_pos
  simp [oneDMat] at hdiag
  linarith

lemma stable_plus_posDef : (oneDMat (5 / 2) + oneDMat (3 / 2)).PosDef := by
  rw [oneDMat_add]
  have h : (5 / 2 + 3 / 2 : ℝ) = 4 := by norm_num
  rw [h]
  exact oneDMat_posDef (4 : ℝ) (by norm_num)

lemma stable_minus_posDef : (oneDMat (5 / 2) - oneDMat (3 / 2)).PosDef := by
  rw [oneDMat_sub]
  have h : (5 / 2 - 3 / 2 : ℝ) = 1 := by norm_num
  rw [h]
  exact oneDMat_posDef (1 : ℝ) (by norm_num)

lemma stable_casida_eigenpair :
    casidaEigen (oneDMat (5 / 2)) (oneDMat (3 / 2))
      (oneDVec 3) (oneDVec (-1)) 2 := by
  rw [casidaEigen_iff_block]
  constructor
  · rw [oneDVec_add, oneDVec_sub, oneDMat_add, oneDMat_mulVec, oneDVec_smul]
    congr 1
    norm_num
  · rw [oneDVec_add, oneDVec_sub, oneDMat_sub, oneDMat_mulVec, oneDVec_smul]
    congr 1
    norm_num

lemma unstable_plus_posDef : (oneDMat 1 + oneDMat 2).PosDef := by
  rw [oneDMat_add]
  have h : (1 + 2 : ℝ) = 3 := by norm_num
  rw [h]
  exact oneDMat_posDef (3 : ℝ) (by norm_num)

lemma unstable_minus_not_posDef : ¬ (oneDMat 1 - oneDMat 2).PosDef := by
  rw [oneDMat_sub]
  have : (1 : ℝ) - 2 = -1 := by norm_num
  rw [this]
  exact oneDMat_not_posDef_of_nonpos (-1) (by norm_num)

lemma oneDMat_mulVec' (a : ℝ) (u : Fin 1 → ℝ) :
    oneDMat a *ᵥ u = a • u := by
  ext i
  fin_cases i
  simp [oneDMat, Matrix.mulVec, dotProduct]

lemma unstable_no_real_eigenpair :
    ∀ (X Y : Fin 1 → ℝ) (ω : ℝ),
      casidaEigen (oneDMat 1) (oneDMat 2) X Y ω → X = 0 ∧ Y = 0 := by
  intro X Y ω h
  rw [casidaEigen_iff_block] at h
  obtain ⟨hplus, hminus⟩ := h
  set U : Fin 1 → ℝ := X + Y
  set V : Fin 1 → ℝ := X - Y
  have hAplus : (oneDMat 1 + oneDMat 2) = oneDMat 3 := by
    rw [oneDMat_add]
    norm_num
  have hAminus : (oneDMat 1 - oneDMat 2) = oneDMat (-1) := by
    rw [oneDMat_sub]
    norm_num
  rw [hAplus, oneDMat_mulVec'] at hplus
  rw [hAminus, oneDMat_mulVec'] at hminus
  -- hplus : 3 • U = ω • V,  hminus : (-1) • V = ω • U
  have hVeq : V = (-ω) • U := by
    have h' := hminus
    have hneg : -(V) = ω • U := by
      simpa using h'
    have := congrArg (fun w => (-1 : ℝ) • w) h'
    simpa [neg_smul, one_smul] using this
  have h3 : (3 : ℝ) • U = (ω * (-ω)) • U := by
    calc
      (3 : ℝ) • U = ω • V := hplus
      _ = ω • ((-ω) • U) := by rw [hVeq]
      _ = (ω * (-ω)) • U := by rw [smul_smul]
  have hcoefzero : (3 + ω ^ 2) • U = 0 := by
    have hneg : (3 : ℝ) • U = (-(ω ^ 2)) • U := by
      rw [h3]
      congr 1
      ring
    have hsum : (3 : ℝ) • U + (ω ^ 2) • U = 0 := by
      rw [hneg]
      simp
    rwa [← add_smul] at hsum
  have hpos : (0 : ℝ) < 3 + ω ^ 2 := by positivity
  have hU : U = 0 := by
    have hne : (3 + ω ^ 2) ≠ 0 := ne_of_gt hpos
    exact (smul_eq_zero.mp hcoefzero).resolve_left hne
  have hV : V = 0 := by
    rw [hVeq, hU, smul_zero]
  have hXeq : X = (2 : ℝ)⁻¹ • (U + V) := by
    dsimp [U, V]
    module
  have hYeq : Y = (2 : ℝ)⁻¹ • (U - V) := by
    dsimp [U, V]
    module
  constructor
  · rw [hXeq, hU, hV]
    simp
  · rw [hYeq, hU, hV]
    simp

lemma stable_sub_eq_one :
    oneDMat (5 / 2) - oneDMat (3 / 2) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [oneDMat_sub]
  have h : (5 / 2 - 3 / 2 : ℝ) = 1 := by norm_num
  rw [h]
  simp [oneDMat]

lemma stable_plus_eq_four :
    oneDMat (5 / 2) + oneDMat (3 / 2) = oneDMat 4 := by
  rw [oneDMat_add]
  norm_num

lemma stable_reducedMatrix :
    reducedMatrix (oneDMat (5 / 2)) (oneDMat (3 / 2)) = oneDMat 4 := by
  unfold reducedMatrix
  rw [stable_sub_eq_one]
  have hsqrt : sqrtMat (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    simp [sqrtMat]
  rw [hsqrt, Matrix.one_mul, Matrix.mul_one, stable_plus_eq_four]

/-- The reduced eigenpair corresponding to the stable Casida witness. -/
lemma stable_reducedEigen :
    reducedEigen (oneDMat (5 / 2)) (oneDMat (3 / 2)) (oneDVec 2) 2 := by
  rw [reducedEigen, stable_reducedMatrix, oneDMat_mulVec, oneDVec_smul]
  congr 1
  norm_num

lemma unstable_minus_negative_eigenvector :
    (oneDMat 1 - oneDMat 2) *ᵥ oneDVec 1 = (-1 : ℝ) • oneDVec 1 := by
  ext i
  fin_cases i
  simp [oneDMat, oneDVec, Matrix.mulVec, dotProduct]
  norm_num

end

end TDDFT
