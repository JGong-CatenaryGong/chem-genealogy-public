import Proofs.Residue
import Proofs.MatrixExp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness bridge between the residue solution and the matrix exponential

理论卡的矩阵形式断言 `N(t)=e^{At}N(0)` 与显式留数公式描述同一个解。本模块先给出一个
标量唯一性引理（`f' = c f` 且 `f(0)=0` 则 `f ≡ 0`，用积分因子
`f(t)e^{-ct}` 的导数为零得到），再沿链的层级归纳，证明对每条成员
（在衰变常数互异的有限前缀上）矩阵指数轨迹的第 `k` 个分量恰等于留数解
`abundance k`。由此得到桥接定理 `abundanceVector_eq_matrixExpFlow`。

The card's matrix form `N(t)=e^{At}N(0)` and the explicit residue formula describe the same
solution. We first prove a scalar uniqueness lemma (`f' = c f` and `f(0)=0` imply `f ≡ 0`,
via the vanishing derivative of the integrating factor `f(t)e^{-ct}`), then induct along the
chain to prove that, on a finite prefix of distinct decay constants, the `k`-th component of
the matrix-exponential flow equals the residue abundance `abundance k`. The bridge theorem is
`abundanceVector_eq_matrixExpFlow`.
-/

namespace Bateman

open scoped BigOperators
open Polynomial Finset

noncomputable section

/-- Scalar uniqueness for `f' = c f` with zero initial value.
标量唯一性：若 `f' = c f` 且 `f(0) = 0`，则 `f ≡ 0`。 -/
lemma eq_zero_of_hasDerivAt_const_mul (f : ℝ → ℝ) (c : ℝ)
    (hf : ∀ t, HasDerivAt f (c * f t) t) (h0 : f 0 = 0) : ∀ t, f t = 0 := by
  set g : ℝ → ℝ := fun t => f t * Real.exp (-c * t) with hg
  have hderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
      have h := hasDerivAt_exp_neg_mul (fun _ => c) 0 t
      simpa using h
    have h2 := (hf t).mul h1
    rw [hg]
    convert h2 using 1
    ring
  have hdiff : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
  have hzero : ∀ t, deriv g t = 0 := fun t => (hderiv t).deriv
  intro t
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hdiff hzero t 0
  have hgt : f t * Real.exp (-c * t) = 0 := by
    rw [hg] at hconst
    simpa [h0] using hconst
  exact (mul_eq_zero.mp hgt).resolve_right (Real.exp_ne_zero _)

/-- Two functions with the same linear right-hand side `c · y + h` and the same initial value
coincide everywhere.
两个具有相同线性右端 `c · y + h` 且初值相同的函数处处相等。 -/
lemma eq_of_hasDerivAt_const_mul_add (f g h : ℝ → ℝ) (c : ℝ)
    (hf : ∀ t, HasDerivAt f (c * f t + h t) t)
    (hg : ∀ t, HasDerivAt g (c * g t + h t) t)
    (h0 : f 0 = g 0) : ∀ t, f t = g t := by
  have hd : ∀ t, HasDerivAt (fun s => f s - g s) (c * (f t - g t)) t := by
    intro t
    have hsub := (hf t).sub (hg t)
    convert hsub using 1
    ring
  have h0' : (fun s => f s - g s) 0 = 0 := by
    simpa [sub_eq_zero] using h0
  have hz := eq_zero_of_hasDerivAt_const_mul (fun s => f s - g s) c hd h0'
  intro t
  have := hz t
  simpa [sub_eq_zero] using this

/-- Componentwise equality of the residue abundance and the matrix-exponential flow, proved by
induction along the chain.  The hypothesis `DistinctOn lam (n-1)` is exactly the card's
distinctness assumption for the `n` members of the chain.
留数解与矩阵指数解逐分量相等（沿链归纳）；`DistinctOn lam (n-1)` 正是卡片对 `n` 个
成员的互异假设。 -/
theorem abundance_eq_flow_component (lam : ℕ → ℝ) (n : ℕ) (N0 : ℝ)
    (hdist : DistinctOn lam (n - 1)) :
    ∀ (k : ℕ) (hk : k < n) (t : ℝ),
      abundance lam N0 k t = matrixExpFlow lam n (initialVector N0 n) t ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk t
    have hfderiv : ∀ s, HasDerivAt
        (fun x => matrixExpFlow lam n (initialVector N0 n) x ⟨0, hk⟩)
        ((-(lam 0)) * matrixExpFlow lam n (initialVector N0 n) s ⟨0, hk⟩ + 0) s := by
      intro s
      have hsf := (hasDerivAt_pi.mp (hasDerivAt_matrixExpFlow lam (initialVector N0 n) s)) ⟨0, hk⟩
      have hval : (Matrix.mulVec (decayMatrix lam n)
          (matrixExpFlow lam n (initialVector N0 n) s)) ⟨0, hk⟩
          = -(lam 0) * matrixExpFlow lam n (initialVector N0 n) s ⟨0, hk⟩ :=
        decayMatrix_mulVec_apply_zero lam _ ⟨0, hk⟩ rfl
      rw [hval] at hsf
      simpa using hsf
    have hgderiv : ∀ s, HasDerivAt (fun x => abundance lam N0 0 x)
        ((-(lam 0)) * abundance lam N0 0 s + 0) s := by
      intro s
      simpa using abundance_hasDerivAt_zero lam N0 s
    have hinit : matrixExpFlow lam n (initialVector N0 n) 0 ⟨0, hk⟩ = abundance lam N0 0 0 := by
      rw [matrixExpFlow_zero]
      simp [initialVector, abundance_initial_zero]
    have heq := eq_of_hasDerivAt_const_mul_add
      (fun x => matrixExpFlow lam n (initialVector N0 n) x ⟨0, hk⟩)
      (fun x => abundance lam N0 0 x) (fun _ => 0) (-(lam 0)) hfderiv hgderiv hinit t
    exact heq.symm
  | succ k ih =>
    intro hk t
    have hk' : k < n := by omega
    have ihf : ∀ s, abundance lam N0 k s
        = matrixExpFlow lam n (initialVector N0 n) s ⟨k, hk'⟩ := ih hk'
    have hdistk : ∀ a ∈ nodeSet (k + 1), ∀ b ∈ nodeSet (k + 1), lam a = lam b → a = b := by
      intro a ha b hb hab
      have ha' : a ≤ k + 1 := by
        have := Finset.mem_range.mp ha
        omega
      have hb' : b ≤ k + 1 := by
        have := Finset.mem_range.mp hb
        omega
      exact hdist a b (by omega) (by omega) hab
    have hfderiv : ∀ s, HasDerivAt
        (fun x => matrixExpFlow lam n (initialVector N0 n) x ⟨k + 1, hk⟩)
        ((-(lam (k + 1))) * matrixExpFlow lam n (initialVector N0 n) s ⟨k + 1, hk⟩
          + lam k * abundance lam N0 k s) s := by
      intro s
      have hsf := (hasDerivAt_pi.mp (hasDerivAt_matrixExpFlow lam (initialVector N0 n) s)) ⟨k + 1, hk⟩
      have hsucc := decayMatrix_mulVec_apply_succ lam
        (matrixExpFlow lam n (initialVector N0 n) s) ⟨k, hk'⟩ (by simpa using hk)
      have hval : (Matrix.mulVec (decayMatrix lam n)
          (matrixExpFlow lam n (initialVector N0 n) s)) ⟨k + 1, hk⟩
          = -(lam (k + 1)) * matrixExpFlow lam n (initialVector N0 n) s ⟨k + 1, hk⟩
            + lam k * matrixExpFlow lam n (initialVector N0 n) s ⟨k, hk'⟩ := by
        simpa using hsucc
      rw [hval] at hsf
      rw [← ihf s] at hsf
      simpa using hsf
    have hgderiv : ∀ s, HasDerivAt (fun x => abundance lam N0 (k + 1) x)
        ((-(lam (k + 1))) * abundance lam N0 (k + 1) s + lam k * abundance lam N0 k s) s := by
      intro s
      have h := abundance_hasDerivAt_succ lam N0 k hdistk s
      convert h using 1
      ring
    have hinit : matrixExpFlow lam n (initialVector N0 n) 0 ⟨k + 1, hk⟩
        = abundance lam N0 (k + 1) 0 := by
      rw [matrixExpFlow_zero]
      have hne : (⟨k + 1, hk⟩ : Fin n).val ≠ 0 := by simp
      rw [abundance_initial_succ lam N0 k hdistk]
      simp [initialVector]
    have heq := eq_of_hasDerivAt_const_mul_add
      (fun x => matrixExpFlow lam n (initialVector N0 n) x ⟨k + 1, hk⟩)
      (fun x => abundance lam N0 (k + 1) x)
      (fun x => lam k * abundance lam N0 k x) (-(lam (k + 1))) hfderiv hgderiv hinit t
    exact heq.symm

/-- **Bridge theorem.**  For distinct decay constants on the finite chain, the abundance
vector built from the Bateman residue sum equals the matrix-exponential flow
`t ↦ e^{tA} N(0)`, i.e. the card's `N(t) = e^{At} N(0)` where `N(0)` is the unique initial
parent vector.
**桥接定理**：衰变常数互异时，留数解向量等于矩阵指数轨迹 `t ↦ e^{tA}N(0)`，
即卡片中 `N(t) = e^{At}N(0)`（`N(0)` 为唯一母核素初值向量）。 -/
theorem abundanceVector_eq_matrixExpFlow (lam : ℕ → ℝ) (n : ℕ) (N0 : ℝ)
    (hdist : DistinctOn lam (n - 1)) (t : ℝ) :
    abundanceVector lam N0 n t = matrixExpFlow lam n (initialVector N0 n) t := by
  funext k
  exact abundance_eq_flow_component lam n N0 hdist k.val k.isLt t

end

end Bateman
