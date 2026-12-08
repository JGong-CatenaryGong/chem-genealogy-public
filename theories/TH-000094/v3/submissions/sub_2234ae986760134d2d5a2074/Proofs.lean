/-
  TH-000094 — Jaynes–Cummings 缀饰态与真空 Rabi 劈裂
  Jaynes–Cummings dressed states and vacuum Rabi splitting

  `Proofs.lean`：基础引理与辅助估计。 / Basic lemmas and auxiliary estimates.
-/
import Definitions
import Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

namespace JC

open ChemLean.Kernel

/-! ## `1/√2` 的代数性质 / Algebra of `1/√2` -/

/-- `1/√2 > 0`。 / `1/√2` is positive. -/
theorem invSqrt2_pos : 0 < invSqrt2 := by
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp only [invSqrt2]
  positivity

/-- `(1/√2)² = 1/2`。 / `(1/√2)² = 1/2`. -/
theorem invSqrt2_sq : invSqrt2 * invSqrt2 = 1 / 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two]
    exact Real.sq_sqrt (by norm_num)
  have h1 : invSqrt2 = (Real.sqrt 2)⁻¹ := by simp [invSqrt2, one_div]
  rw [h1, ← mul_inv, hs]
  norm_num

/-- `1/√2 ≠ 0`。 / `1/√2` is nonzero. -/
theorem invSqrt2_ne_zero : invSqrt2 ≠ 0 := ne_of_gt invSqrt2_pos

/-! ## 公共因子 `√(n+1)` 与 `g√(n+1)` / The common factors -/

/-- `√(n+1) > 0`。 / `√(n+1)` is positive. -/
theorem sqrt_succ_pos (n : ℕ) : 0 < Real.sqrt ((n : ℝ) + 1) :=
  Real.sqrt_pos.2 (by positivity)

/-- 平方根严格单调地抬升光子数。 / The square root is strictly increasing in `n`. -/
theorem sqrt_succ_lt_sqrt_succ_succ (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) < Real.sqrt (((n + 1 : ℕ)) + 1) := by
  have h : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    linarith
  exact Real.sqrt_lt_sqrt (by positivity) h

/-- 耦合能量 `ℏg√(n+1)` 在 `ℏ > 0`、`g > 0` 下为正。 / Positivity of the coupling energy. -/
theorem couplingEnergy_pos {hbar g : ℝ} (hh : 0 < hbar) (hg : 0 < g) (n : ℕ) :
    0 < couplingEnergy hbar g n := by
  unfold couplingEnergy rabiFreq
  exact mul_pos hh (mul_pos hg (sqrt_succ_pos n))

/-- 耦合能量关于 `g` 严格单调。 / Strict monotonicity of the coupling energy in `g`. -/
theorem couplingEnergy_strictMono {hbar : ℝ} (hh : 0 < hbar) {g₁ g₂ : ℝ} (h : g₁ < g₂)
    (n : ℕ) : couplingEnergy hbar g₁ n < couplingEnergy hbar g₂ n := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := sqrt_succ_pos n
  have hr : rabiFreq g₁ n < rabiFreq g₂ n := by
    unfold rabiFreq
    exact mul_lt_mul_of_pos_right h hs
  unfold couplingEnergy
  exact mul_lt_mul_of_pos_left hr hh

/-- 劈裂恰好是耦合能量的两倍。 / The splitting is twice the coupling energy. -/
theorem spectralSplitting_eq_two_mul (hbar g : ℝ) (n : ℕ) :
    spectralSplitting hbar g n = 2 * couplingEnergy hbar g n := by
  unfold spectralSplitting
  ring

/-! ## 缀饰基的正交归一性 / Orthonormality of the dressed basis -/

theorem dot_self_dressedPlus : dot dressedPlus dressedPlus = 1 := by
  unfold dot dressedPlus
  nlinarith [invSqrt2_sq]

theorem dot_self_dressedMinus : dot dressedMinus dressedMinus = 1 := by
  unfold dot dressedMinus
  nlinarith [invSqrt2_sq]

theorem dot_dressedPlus_dressedMinus : dot dressedPlus dressedMinus = 0 := by
  unfold dot dressedPlus dressedMinus
  nlinarith [invSqrt2_sq]

end JC
