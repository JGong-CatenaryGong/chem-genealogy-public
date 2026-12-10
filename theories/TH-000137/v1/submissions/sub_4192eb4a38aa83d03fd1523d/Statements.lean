import Proofs

/-!
# Statements of the Bateman decay-chain results

理论卡 TH-000137 的主结果集中在本模块：留数求和公式（`bateman_formula`）、
留数解满足链式平衡方程与初值条件（`bateman_residue_solution`、`bateman_first_species`）、
矩阵指数解（`bateman_matrix_exp`），以及 `t = 0` 处交错和为零（`alternating_sum_vanish`）。
所有定理的假设均来自理论卡：衰变常数互异且为正；矩阵指数陈述不要求互异。

This module collects the main results of theory card TH-000137: the residue-sum formula
(`bateman_formula`), the chain balance equations and initial conditions satisfied by the
residue solution (`bateman_residue_solution`, `bateman_first_species`), the matrix-exponential
solution (`bateman_matrix_exp`), and the vanishing of the alternating sum at `t = 0`
(`alternating_sum_vanish`). Every hypothesis comes from the card: decay constants are
distinct and positive for the residue formula, while the matrix-exponential statement
requires no distinctness.
-/

namespace Bateman

open scoped BigOperators
open Polynomial Finset

noncomputable section

/-- The Bateman residue formula in the card's notation: for the `i+1`-st member,
`N_{i+1}(t) = N_1(0) · ∏_{j<i+1} λ_j · ∑_{k≤i} e^{-λ_k t} / ∏_{j≤i, j≠k} (λ_j - λ_k)`.
本定理把卡片的留数求和公式与其 Lean 定义对应起来。 -/
theorem bateman_formula (lam : ℕ → ℝ) (N0 : ℝ) (i : ℕ) (t : ℝ) :
    abundance lam N0 i t
      = N0 * (∏ j ∈ Finset.range i, lam j) *
          (∑ k ∈ nodeSet i,
            Real.exp (-(lam k) * t) * (batemanDenom lam (nodeSet i) k)⁻¹) :=
  rfl

/-- The first chain member: `N_1(t) = N_1(0) e^{-λ_1 t}`, its balance equation, and the
empty-product convention `N_1(0) = N_1(0)`.
第一个核素：指数衰减、平衡方程与空积约定。 -/
theorem bateman_first_species (lam : ℕ → ℝ) (N0 : ℝ) (t : ℝ) :
    HasDerivAt (fun u => abundance lam N0 0 u) (-(lam 0) * abundance lam N0 0 t) t ∧
      abundance lam N0 0 t = N0 * Real.exp (-(lam 0) * t) ∧
      abundance lam N0 0 0 = N0 := by
  refine ⟨abundance_hasDerivAt_zero lam N0 t, abundance_zero lam N0 t, ?_⟩
  rw [abundance_zero, mul_zero, Real.exp_zero, mul_one]

/-- The residue sum of the `i+1`-st member satisfies the chain balance equation
`Ṅ_{i+2} = λ_{i+1} N_{i+1} - λ_{i+2} N_{i+2}` and starts at zero, for distinct positive
decay constants.
留数解满足链式平衡方程并在 `t = 0` 处取零。 -/
theorem bateman_residue_solution (lam : ℕ → ℝ) (N0 : ℝ) (i : ℕ)
    (_hpos : PositiveOn lam (i + 1)) (hdist : DistinctOn lam (i + 1)) (t : ℝ) :
    HasDerivAt (fun u => abundance lam N0 (i + 1) u)
        (lam i * abundance lam N0 i t - lam (i + 1) * abundance lam N0 (i + 1) t) t ∧
      abundance lam N0 (i + 1) 0 = 0 := by
  have hv : ∀ a ∈ nodeSet (i + 1), ∀ b ∈ nodeSet (i + 1), lam a = lam b → a = b := by
    intro a ha b hb hab
    exact hdist a b (by simpa [nodeSet] using ha) (by simpa [nodeSet] using hb) hab
  refine ⟨abundance_hasDerivAt_succ lam N0 i hv t, ?_⟩
  rw [abundance, nodeSet]
  have hcard : 2 ≤ (Finset.range (i + 1 + 1)).card := by
    rw [Finset.card_range]
    omega
  have hzero := residueSum_zero_of_nodup lam (Finset.range (i + 1 + 1)) hcard (by
    intro a ha b hb hab
    exact hv a (by simpa [nodeSet] using ha) b (by simpa [nodeSet] using hb) hab)
  rw [hzero, mul_zero]

/-- The alternating residue sum vanishes at `t = 0` for every chain member with at least two
ancestors, i.e. the card's statement that the alternating sum vanishes at `t = 0` for `n > 1`.
交错留数求和 `t = 0` 处为零（卡片中 `n > 1` 的断言）。 -/
theorem alternating_sum_vanish (lam : ℕ → ℝ) (i : ℕ) (hdist : DistinctOn lam (i + 1)) :
    residueSum lam (nodeSet (i + 1)) 0 = 0 := by
  rw [nodeSet]
  refine residueSum_zero_of_nodup lam (Finset.range (i + 1 + 1)) ?_ ?_
  · rw [Finset.card_range]
    omega
  · intro a ha b hb hab
    exact hdist a b (by simpa using ha) (by simpa using hb) hab

/-- The matrix-exponential statement: `N(t) = exp(t A) N(0)` solves `Ṅ = A N` and starts at
`N(0)`, for the lower bidiagonal decay matrix, with no distinctness assumption.
矩阵指数陈述：`N(t) = exp(tA) N(0)` 满足 `Ṅ = A N` 且初值为 `N(0)`，不要求衰变常数互异。 -/
theorem bateman_matrix_exp (lam : ℕ → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u => matrixExpFlow lam n v u)
        (Matrix.mulVec (decayMatrix lam n) (matrixExpFlow lam n v t)) t ∧
      matrixExpFlow lam n v 0 = v :=
  ⟨hasDerivAt_matrixExpFlow lam v t, matrixExpFlow_zero lam v⟩

/-- **The card's matrix form of the chain solution.**  With distinct decay constants on the
`n`-member chain, the abundance vector built from the Bateman residue sum equals the
matrix-exponential flow `t ↦ e^{tA} N(0)` of the lower bidiagonal decay matrix.
**卡片的链解矩阵形式**：`n` 个成员衰变常数互异时，留数解向量等于下双对角矩阵的矩阵
指数轨迹 `t ↦ e^{tA}N(0)`。 -/
theorem bateman_chain_matrix_form (lam : ℕ → ℝ) (n : ℕ) (N0 : ℝ)
    (hdist : DistinctOn lam (n - 1)) (t : ℝ) :
    abundanceVector lam N0 n t = matrixExpFlow lam n (initialVector N0 n) t :=
  abundanceVector_eq_matrixExpFlow lam n N0 hdist t

end

end Bateman
