import Statements

/-!
# Concrete non-vacuity checks for the Bateman decay-chain artifact

本模块给出可机械检查的非平凡性证据：两核素链的留数公式被显式展开为
`N_1(0) λ_1 (e^{-λ_1 t}/(λ_2-λ_1) + e^{-λ_2 t}/(λ_1-λ_2))`；该公式在 `t = 0` 处为零；
两核素下双对角矩阵的对角元与次对角元取到卡片所述的值；并且主定理的互异性与正性
假设可以被具体满足（`λ_k = k` 与 `λ_k = k+1`）。

This module records machine-checkable non-vacuity evidence: for a two-member chain the
residue formula expands explicitly to
`N_1(0) λ_1 (e^{-λ_1 t}/(λ_2-λ_1) + e^{-λ_2 t}/(λ_1-λ_2))`, which vanishes at `t = 0`;
the two-by-two lower bidiagonal matrix has exactly the card's diagonal and subdiagonal
entries; and the distinctness and positivity hypotheses of the main theorems are satisfiable
(`λ_k = k` and `λ_k = k+1`).
-/

namespace Bateman

open scoped BigOperators
open Polynomial Finset

noncomputable section

/-- Two-member Bateman residue formula in closed form.
两核素链的留数公式的显式闭式。 -/
theorem two_species_formula (lam : ℕ → ℝ) (N0 t : ℝ) :
    abundance lam N0 1 t
      = N0 * lam 0 *
        (Real.exp (-(lam 0) * t) * (lam 1 - lam 0)⁻¹ +
         Real.exp (-(lam 1) * t) * (lam 0 - lam 1)⁻¹) := by
  rw [abundance, rateProduct, nodeSet, residueSum]
  have hr : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  rw [hr]
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  have h0 : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
  have h1 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  simp [batemanDenom, h0, h1]

/-- The two-member daughter abundance starts at zero for distinct decay constants, the
card's `N_2(0) = 0` initial condition.
两核素链中子核素初值为零（卡片中的 `N_2(0) = 0`）。 -/
theorem two_species_initial (lam : ℕ → ℝ) (N0 : ℝ) (h : lam 0 ≠ lam 1) :
    abundance lam N0 1 0 = 0 := by
  rw [two_species_formula]
  have h1 : lam 1 - lam 0 ≠ 0 := sub_ne_zero.mpr h.symm
  have h2 : lam 0 - lam 1 ≠ 0 := sub_ne_zero.mpr h
  simp only [mul_zero, Real.exp_zero]
  field_simp [h1, h2]
  ring

/-- The two-by-two lower bidiagonal matrix has diagonal `-λ_1` and subdiagonal `λ_1`.
两阶下双对角矩阵的对角元为 `-λ_1`、次对角元为 `λ_1`。 -/
theorem decayMatrix_two_entries (lam : ℕ → ℝ) :
    decayMatrix lam 2 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ = -(lam 0) ∧
      decayMatrix lam 2 ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = lam 0 ∧
      decayMatrix lam 2 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ = -(lam 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [decayMatrix]

/-- The distinctness hypothesis of the residue formula is satisfiable: `λ_k = k`.
留数公式的互异性假设可满足：取 `λ_k = k`。 -/
theorem distinctOn_natCast : DistinctOn (fun k : ℕ => (k : ℝ)) 2 := by
  intro a b _ _ h
  have h' : (a : ℝ) = (b : ℝ) := h
  exact_mod_cast h'

/-- The positivity hypothesis of the residue formula is satisfiable: `λ_k = k+1`.
留数公式的正性假设可满足：取 `λ_k = k+1`。 -/
theorem positiveOn_natCast_succ : PositiveOn (fun k : ℕ => ((k : ℝ) + 1)) 2 := by
  intro a _
  have h : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  linarith

end

end Bateman
