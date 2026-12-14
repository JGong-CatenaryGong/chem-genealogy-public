import Statements
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

open scoped InnerProductSpace
open ComplexConjugate

namespace DPT

noncomputable section

abbrev TwoD := EuclideanSpace ℂ (Fin 2)

def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def diagMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma sigmaX_isHermitian : sigmaX.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j; fin_cases i <;> fin_cases j <;> simp [sigmaX]

lemma diagMat_isHermitian : diagMat.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j; fin_cases i <;> fin_cases j <;> simp [diagMat]

def witnessH0 : TwoD →ₗ[ℂ] TwoD := 0
def witnessVx : TwoD →ₗ[ℂ] TwoD := sigmaX.toEuclideanLin
def witnessVd : TwoD →ₗ[ℂ] TwoD := diagMat.toEuclideanLin

lemma witnessH0_isSymmetric : witnessH0.IsSymmetric := by
  intro x y; simp [witnessH0]
lemma witnessVx_isSymmetric : witnessVx.IsSymmetric := by
  unfold witnessVx
  exact (Matrix.isSymmetric_toEuclideanLin_iff (A := sigmaX)).mpr sigmaX_isHermitian
lemma witnessVd_isSymmetric : witnessVd.IsSymmetric := by
  unfold witnessVd
  exact (Matrix.isSymmetric_toEuclideanLin_iff (A := diagMat)).mpr diagMat_isHermitian

def e0 : TwoD := EuclideanSpace.basisFun (Fin 2) ℂ 0
def e1 : TwoD := EuclideanSpace.basisFun (Fin 2) ℂ 1

lemma witnessVx_e0 : witnessVx e0 = e1 := by
  simp [witnessVx, e0, e1, sigmaX, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
lemma witnessVx_e1 : witnessVx e1 = e0 := by
  simp [witnessVx, e0, e1, sigmaX, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
lemma witnessVd_e0 : witnessVd e0 = e0 := by
  simp [witnessVd, e0, e1, diagMat, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
lemma witnessVd_e1 : witnessVd e1 = -e1 := by
  simp [witnessVd, e0, e1, diagMat, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have : inner ℂ e0 e0 = 0 := by rw [h, inner_zero_right]
  have h1 : inner ℂ e0 e0 = 1 := by
    simpa [e0] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_one 0
  rw [h1] at this; norm_num at this

lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have : inner ℂ e1 e1 = 0 := by rw [h, inner_zero_right]
  have h1 : inner ℂ e1 e1 = 1 := by
    simpa [e1] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_one 1
  rw [h1] at this; norm_num at this

lemma diagonal_expectation_witness :
    inner ℂ e0 (witnessVx e0) = 0 ∧ inner ℂ e1 (witnessVx e1) = 0 ∧
    witnessVx (e0 + e1) = e0 + e1 ∧ witnessVx (e0 - e1) = -(e0 - e1) ∧
    e0 + e1 ≠ 0 ∧ e0 - e1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessVx_e0]
    simpa [e0, e1] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  · rw [witnessVx_e1]
    have h : inner ℂ e1 e0 = 0 := by
      simpa [e0, e1] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
    rw [h]
  · rw [map_add, witnessVx_e0, witnessVx_e1, add_comm]
  · rw [map_sub, witnessVx_e0, witnessVx_e1]; abel
  · intro h
    have hinner : inner ℂ e0 (e0 + e1) = 1 := by
      rw [inner_add_right]
      have h1 : inner ℂ e0 e1 = 0 := by
        simpa [e0, e1] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
      have h0 : inner ℂ e0 e0 = 1 := by
        simpa [e0] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_one 0
      rw [h0, h1, add_zero]
    rw [h, inner_zero_right] at hinner; norm_num at hinner
  · intro h
    have hinner : inner ℂ e0 (e0 - e1) = 1 := by
      rw [inner_sub_right]
      have h1 : inner ℂ e0 e1 = 0 := by
        simpa [e0, e1] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
      have h0 : inner ℂ e0 e0 = 1 := by
        simpa [e0] using (EuclideanSpace.basisFun (Fin 2) ℂ).inner_eq_one 0
      rw [h0, h1, sub_zero]
    rw [h, inner_zero_right] at hinner; norm_num at hinner

lemma witnessH0_degEigenspace_top :
    degEigenspace witnessH0 0 = ⊤ := by
  ext x
  simp [degEigenspace, witnessH0, Module.End.mem_eigenspace_iff]

lemma witnessD_finrank : Module.finrank ℂ (degEigenspace witnessH0 0) = 2 := by
  rw [witnessH0_degEigenspace_top, finrank_top, finrank_euclideanSpace_fin]

lemma witnessH0_gap : HasPositiveOutsideGap witnessH0 0 := by
  refine ⟨1, by norm_num, ?_⟩
  intro μ hμ hne
  rcases Module.End.HasEigenvalue.exists_hasEigenvector hμ with ⟨v, hv⟩
  have hsm : μ • v = 0 := by
    have h := hv.apply_eq_smul
    simpa [witnessH0] using h.symm
  have hμ0 : μ = 0 := by
    rcases smul_eq_zero.mp hsm with h | h
    · exact h
    · exact absurd h hv.2
  exact absurd hμ0 hne

def vals : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

def witnessG : OrthonormalBasis (Fin 2) ℂ (degEigenspace witnessH0 0) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).map
    (LinearIsometryEquiv.ofTop (E := TwoD) (degEigenspace witnessH0 0) witnessH0_degEigenspace_top).symm

lemma witnessG_apply0 : ((witnessG 0 : (degEigenspace witnessH0 0)) : TwoD) = e0 := by
  simp [witnessG, e0, OrthonormalBasis.map_apply]

lemma witnessG_apply1 : ((witnessG 1 : (degEigenspace witnessH0 0)) : TwoD) = e1 := by
  simp [witnessG, e1, OrthonormalBasis.map_apply]

lemma witnessG_good : IsGoodStateBasis (degEigenspace witnessH0 0) witnessVd witnessG vals := by
  intro a
  apply Subtype.ext
  fin_cases a
  · change ((projectedPerturbation (degEigenspace witnessH0 0) witnessVd (witnessG 0) : degEigenspace witnessH0 0) : TwoD) =
      ((vals 0 : ℂ) • (witnessG 0 : TwoD))
    simp [projectedPerturbation, witnessH0_degEigenspace_top, witnessG_apply0,
      witnessVd_e0, vals]
  · change ((projectedPerturbation (degEigenspace witnessH0 0) witnessVd (witnessG 1) : degEigenspace witnessH0 0) : TwoD) =
      ((vals 1 : ℂ) • (witnessG 1 : TwoD))
    simp [projectedPerturbation, witnessH0_degEigenspace_top, witnessG_apply1,
      witnessVd_e1, vals]

lemma vals_injective : Function.Injective vals := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · norm_num [vals] at h
  · norm_num [vals] at h
  · rfl

end
end DPT

namespace DPT

noncomputable section

def witnessEfun : ℝ → ℝ := fun lam => lam * vals 0
def witnessPsi : ℝ → TwoD := fun _ => (witnessG 0 : TwoD)

lemma witnessEfun_analytic : AnalyticAt ℝ witnessEfun 0 := by
  unfold witnessEfun
  exact analyticAt_id.mul analyticAt_const

lemma witnessPsi_analytic : AnalyticAt ℝ witnessPsi 0 := by
  unfold witnessPsi
  exact analyticAt_const

lemma witness_branch : IsEigenbranch witnessH0 witnessVd witnessEfun witnessPsi := by
  intro lam
  have hVg : witnessVd (witnessG 0 : TwoD) = (vals 0 : ℂ) • (witnessG 0 : TwoD) := by
    have h := goodEq_of_isGoodStateBasis witnessG_good 0
    have hcomp : compressedOperator (degEigenspace witnessH0 0) witnessVd
        (witnessG 0 : TwoD) = witnessVd (witnessG 0 : TwoD) := by
      simp [compressedOperator, Submodule.starProjection_top, witnessH0_degEigenspace_top]
    rwa [hcomp] at h
  have hcast : ((lam * vals 0 : ℝ) : ℂ) = (lam : ℂ) * (vals 0 : ℂ) := by
    push_cast; ring
  calc
    perturbedOp witnessH0 witnessVd lam (witnessPsi lam)
        = (lam : ℂ) • witnessVd (witnessG 0 : TwoD) := by
          simp [perturbedOp, witnessH0, witnessPsi]
    _ = (lam : ℂ) • ((vals 0 : ℂ) • (witnessG 0 : TwoD)) := by rw [hVg]
    _ = ((lam : ℂ) * (vals 0 : ℂ)) • (witnessG 0 : TwoD) :=
          smul_smul (lam : ℂ) (vals 0 : ℂ) (witnessG 0 : TwoD)
    _ = ((lam * vals 0 : ℝ) : ℂ) • (witnessG 0 : TwoD) := by rw [hcast]
    _ = (witnessEfun lam : ℂ) • witnessPsi lam := by simp [witnessEfun, witnessPsi]

lemma witnessEfun_deriv : deriv witnessEfun 0 = vals 0 := by
  unfold witnessEfun
  have h' := (hasDerivAt_id (0 : ℝ)).mul_const (vals 0)
  simpa using h'.deriv

lemma witnessEfun_second_deriv : deriv (deriv witnessEfun) 0 = 0 := by
  have hder : deriv witnessEfun = fun _ => vals 0 := by
    funext x
    unfold witnessEfun
    have h := ((hasDerivAt_id x).mul_const (vals 0)).deriv
    simpa using h
  rw [hder]
  simp

lemma witnessPsi_zero : witnessPsi 0 = (witnessG 0 : TwoD) := rfl

theorem witness_second_order_instance :
    deriv witnessEfun 0 = vals 0 ∧
    ∃ (k : ℕ)
      (b : OrthonormalBasis (Fin k) ℂ (degEigenspace witnessH0 0)ᗮ)
      (Eout : Fin k → ℝ),
      (∀ m : Fin k, witnessH0 (b m : TwoD) = (Eout m : ℂ) • (b m : TwoD)) ∧
      (∀ m : Fin k, (0 : ℝ) - Eout m ≠ 0) ∧
      (∀ m : Fin k, ∃ δ : ℝ, 0 < δ ∧ δ ≤ |Eout m - 0|) ∧
      deriv (deriv witnessEfun) 0 / 2 =
        secondOrderEnergyCoefficient 0 Eout witnessVd (witnessG 0 : TwoD)
          (fun m : Fin k => (b m : TwoD)) := by
  have hmain := analytic_branch_second_order witnessH0_isSymmetric witnessVd_isSymmetric
    witnessH0_gap witnessG_good witnessD_finrank (by norm_num : 1 < 2) 0 vals_injective witness_branch
    witnessEfun_analytic witnessPsi_analytic (by simp [witnessEfun]) witnessPsi_zero
  refine ⟨hmain.1, ?_⟩
  rcases hmain.2 with ⟨k, b, Eout, heigen, hsub, hgapb, hcoeff, hO⟩
  exact ⟨k, b, Eout, heigen, hsub, hgapb, hcoeff⟩

end
end DPT
