import Definitions
import Proofs.Residue
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Matrix-exponential form of the decay chain

理论卡 TH-000137 的矩阵形式：把链式平衡方程写成 `Ṅ = A N`，其中 `A` 是下双对角矩阵，
对角元为 `-λ_i`、次对角元为 `λ_{i-1}`。本模块证明矩阵指数
`N(t) = exp(t A) N(0)` 满足该方程（对任意衰变常数，包括衰变常数相等的情形），
并给出矩阵-向量乘积的分量分解，为后续关系分析提供可机械检查的接口。

The matrix form of the chain is `Ṅ = A N`, where `A` is lower bidiagonal with diagonal
`-λ_i` and subdiagonal `λ_{i-1}`. We prove that the matrix exponential
`N(t) = exp(t A) N(0)` solves this equation for arbitrary decay constants — including the
coincident-constant limit — and give the component decomposition of the matrix-vector
product as a machine-checkable interface for later relation analysis.
-/

namespace Bateman

open scoped BigOperators Matrix.Norms.Frobenius
open Polynomial Finset

noncomputable section

variable {n : ℕ}

/-- Matrix-vector multiplication viewed as a linear map in the matrix argument.
把矩阵-向量乘法视为关于矩阵变量的线性映射。 -/
def mulVecFun (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun M := Matrix.mulVec M v
  map_add' M N := Matrix.add_mulVec M N v
  map_smul' c M := Matrix.smul_mulVec c M v

/-- **Matrix-exponential solution.**  The flow `t ↦ exp(t A) N(0)` satisfies the balance
equation `Ṅ = A N` for the lower bidiagonal decay matrix, for arbitrary decay constants.
This covers the card's remark that the matrix-exponential statement remains valid when
decay constants coincide.
**矩阵指数解**：对任意衰变常数（包括相等等情形），`t ↦ exp(t A) N(0)` 满足平衡方程。 -/
theorem hasDerivAt_matrixExpFlow (lam : ℕ → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u => matrixExpFlow lam n v u)
      (Matrix.mulVec (decayMatrix lam n) (matrixExpFlow lam n v t)) t := by
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.mulVec M v) := by
    simpa using (continuous_id.matrix_mulVec
      (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℝ => v))
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.mk (mulVecFun v) hcont
  have hbase : HasFDerivAt (fun s : ℝ => NormedSpace.exp (s • decayMatrix lam n))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (decayMatrix lam n)).smulRight
        (NormedSpace.exp (t • decayMatrix lam n))) t :=
    hasFDerivAt_exp_smul_const' (𝕂 := ℝ) (𝕊 := ℝ)
      (𝔸 := Matrix (Fin n) (Fin n) ℝ) (decayMatrix lam n) t
  have hL : HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.mulVec M v) L
      (NormedSpace.exp (t • decayMatrix lam n)) := by
    simpa [L, mulVecFun] using L.hasFDerivAt
  have hcomp := hL.comp t hbase
  have hderiv := hcomp.hasDerivAt
  have hg : ((L ∘SL (((1 : ℝ →L[ℝ] ℝ).smulRight (decayMatrix lam n)).smulRight
      (NormedSpace.exp (t • decayMatrix lam n)))) 1)
      = Matrix.mulVec (decayMatrix lam n)
          (Matrix.mulVec (NormedSpace.exp (t • decayMatrix lam n)) v) := by
    simp [L, mulVecFun, Matrix.mulVec_mulVec]
  convert hderiv using 1
  · rfl
  · exact hg.symm

/-- The matrix-exponential flow starts at the initial vector since `exp 0 = 1`.
矩阵指数轨迹的初值等于初始向量（因 `exp 0 = 1`）。 -/
theorem matrixExpFlow_zero (lam : ℕ → ℝ) (v : Fin n → ℝ) :
    matrixExpFlow lam n v 0 = v := by
  simp [matrixExpFlow, NormedSpace.exp_zero]

/-- The card's equal-decay-constant remark: the matrix-exponential statement holds when all
decay constants coincide, in which case no residue denominators are available.
衰变常数全部相等时（此时留数分母不存在），矩阵指数陈述仍然成立。 -/
theorem hasDerivAt_matrixExpFlow_const (c : ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u => matrixExpFlow (fun _ => c) n v u)
      (Matrix.mulVec (decayMatrix (fun _ => c) n)
        (matrixExpFlow (fun _ => c) n v t)) t :=
  hasDerivAt_matrixExpFlow (fun _ => c) v t

/-- Component formula of the balance equation at the parent `i` with `i.val = 0`.
`i.val = 0` 处（母核素）平衡方程的分量形式。 -/
lemma decayMatrix_mulVec_apply_zero (lam : ℕ → ℝ) (w : Fin n → ℝ) (i : Fin n)
    (hi : i.val = 0) :
    Matrix.mulVec (decayMatrix lam n) w i = -(lam 0) * w i := by
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single i]
  · rw [decayMatrix]
    simp [hi]
  · intro k _ hki
    rw [decayMatrix]
    have hne : i.val ≠ k.val + 1 := by
      rw [hi]
      omega
    have hik : i ≠ k := fun h => hki h.symm
    simp [hik, hne]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

/-- Component formula of the balance equation at the `j+1`-st species.
第 `j+2` 个核素处平衡方程的分量形式。 -/
lemma decayMatrix_mulVec_apply_succ (lam : ℕ → ℝ) (w : Fin n → ℝ) (j : Fin n)
    (hj : j.val + 1 < n) :
    Matrix.mulVec (decayMatrix lam n) w ⟨j.val + 1, hj⟩
      = -(lam (j.val + 1)) * w ⟨j.val + 1, hj⟩ + lam j.val * w j := by
  set i : Fin n := ⟨j.val + 1, hj⟩ with hi
  have hji : j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    simp [hi] at hv
  have hij : i ≠ j := fun h => hji h.symm
  rw [Matrix.mulVec_apply_eq_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have htail : (∑ k ∈ Finset.univ.erase i, (decayMatrix lam n) i k * w k)
      = (decayMatrix lam n) i j * w j := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro k hk hkj
      rw [Finset.mem_erase] at hk
      obtain ⟨hki, -⟩ := hk
      have hkne : i.val ≠ k.val + 1 := by
        intro h
        have hkv : k.val = j.val := by
          simp [hi] at h
          omega
        exact hkj (Fin.ext hkv)
      have hik : i ≠ k := fun h => hki h.symm
      rw [decayMatrix]
      simp [hik, hkne]
    · intro hmem
      exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hmem
  rw [htail]
  have hii : (decayMatrix lam n) i i = -(lam (j.val + 1)) := by
    rw [decayMatrix]
    simp [hi]
  have hij' : (decayMatrix lam n) i j = lam j.val := by
    rw [decayMatrix]
    split_ifs with h1 h2
    · exact absurd h1 hij
    · rfl
    · exact absurd (by simp [hi]) h2
  rw [hii, hij']
  simp [hi]
  ring

end

end Bateman
