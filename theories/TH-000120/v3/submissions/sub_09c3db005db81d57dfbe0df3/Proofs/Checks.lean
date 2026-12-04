/-
  Theory TH-000120 — RAOULT
  Proofs/Checks.lean — 非平凡性检查与假设必要性 / nontriviality and hypothesis-necessity checks

  【中文】本模块给出具体数值见证，证明主定理不是定义展开：
  * `raoultLaw_demo`：双组元 `x = (1/2, 1/2)`、`p^* = (2, 4)` 时 Raoult 定律给出 `p = (1, 2)`；
  * `demoMixture_entropy_pos` / `demoMixture_gibbs_neg`：等摩尔双组元混合的 `Δ_mix S > 0`、
    `Δ_mix G < 0`，并用 `Real.log_inv` 给出具体值 `Δ_mix S = 2 ln 2`；
  * `singleMixture_entropy_eq_zero`：单组元（退化）混合的 `Δ_mix S = 0`，说明严格性条件
    "至少两个正物质的量"不可去掉；
  * `raoultLaw_hypotheses_at_zero`：`x_i = 0` 时 `x_i > 0` 假设失效，Raoult 结论在实数 `log`
    模型下不再成立（对应 `0 ln 0 = 0` 约定与物理 `-∞` 极限的差别）。

  [English] This module gives concrete numeric witnesses showing that the main theorems are
  not definitional unfoldings:
  * `raoultLaw_demo`: for two components with `x = (1/2, 1/2)` and `p^* = (2, 4)`, Raoult's law
    gives `p = (1, 2)`;
  * `demoMixture_entropy_pos` / `demoMixture_gibbs_neg`: for an equimolar two-component mixture
    `Δ_mix S > 0` and `Δ_mix G < 0`, with the exact value `Δ_mix S = 2 ln 2` via `Real.log_inv`;
  * `singleMixture_entropy_eq_zero`: a single-component (degenerate) mixture has `Δ_mix S = 0`,
    showing that the strictness condition "at least two positive amounts" cannot be dropped;
  * `raoultLaw_hypotheses_at_zero`: when `x_i = 0` the hypothesis `x_i > 0` fails and Raoult's
    conclusion no longer holds in the real-`log` model (the `0 ln 0 = 0` convention versus the
    physical `-∞` limit).
-/
import Definitions
import Proofs.Entropy
import Proofs.RaoultLaw
import Proofs.Mixing
import Mathlib.Tactic.NormNum

namespace Raoult

open scoped BigOperators

/-! ### 具体 Raoult 实例 / concrete Raoult instance -/

/-- 【中文】双组元摩尔分数 `x = (1/2, 1/2)`。 [English] Two-component mole fractions `x = (1/2, 1/2)`. -/
noncomputable def demoX : Fin 2 → ℝ := fun _ => 1 / 2

/-- 【中文】纯组元蒸气压 `p^* = (2, 4)`。 [English] Pure vapor pressures `p^* = (2, 4)`. -/
def demoPStar : Fin 2 → ℝ := fun i => if i = 0 then 2 else 4

/-- 【中文】由 Raoult 定律给出的分压 `p = (1, 2)`。 [English] Partial pressures `p = (1, 2)` given by Raoult's law. -/
def demoP : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

/-- 【中文】纯组元化学势（取 0）。 [English] Pure-component chemical potentials (set to 0). -/
def demoMuStar : Fin 2 → ℝ := fun _ => 0

/-- 【中文】理想蒸气化学势 `ν_i = 0 + ln(1/2)`。 [English] Ideal-vapor chemical potentials `ν_i = 0 + ln(1/2)`. -/
noncomputable def demoNu : Fin 2 → ℝ := fun _ => Real.log (1 / 2)

/-- 【中文】纯蒸气化学势（取 0，与纯组元化学势匹配）。 [English] Pure-vapor chemical potentials (set to 0, matching the pure-component values). -/
def demoNuStar : Fin 2 → ℝ := fun _ => 0

/-- 【中文】具体见证：`x_i > 0`、理想蒸气律、纯参考匹配与化学平衡下，Raoult 定律给出
`demoP i = demoX i * demoPStar i`（即 `1 = (1/2)·2`、`2 = (1/2)·4`）。
    [English] Concrete witness: under `x_i > 0`, the ideal-vapor law, pure-reference matching
    and chemical equilibrium, Raoult's law gives `demoP i = demoX i * demoPStar i` (that is,
    `1 = (1/2)·2` and `2 = (1/2)·4`). -/
theorem raoultLaw_demo (i : Fin 2) : demoP i = demoX i * demoPStar i := by
  apply raoultLaw_explicit demoX demoMuStar demoNu demoNuStar demoP demoPStar 1 1
    (by norm_num) (by norm_num)
  · intro _; norm_num [demoX]
  · intro j; fin_cases j <;> norm_num [demoP]
  · intro j; fin_cases j <;> norm_num [demoPStar]
  · intro j; fin_cases j <;> norm_num [demoNu, demoNuStar, demoP, demoPStar]
  · intro j; simp [demoNuStar, demoMuStar]
  · intro j; fin_cases j <;> norm_num [demoMuStar, demoNu, demoX]

/-- 【中文】边界情形 `x = (0, 1)`：仍是合法的摩尔分数（非负、和为 1）。
    [English] Boundary case `x = (0, 1)`: still a valid mole-fraction vector (nonnegative, sums to 1). -/
def zeroX : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- 【中文】`x_i = 0` 时 `x_i > 0` 假设不可去掉：取 `x = (0,1)`、`p = p^* = 1`、`ν^* = μ^* = 0`，
理想蒸气律、纯参考匹配与化学平衡都成立，但 Raoult 结论 `p_i = x_i p_i^*` 在 `i = 0` 处失败
（左边 `1`，右边 `0`）。这对应 `0 ln 0 = 0` 约定与物理上 `μ_i → -∞`、`p_i → 0` 的差别。
    [English] The hypothesis `x_i > 0` cannot be dropped: with `x = (0,1)`, `p = p^* = 1` and
    `ν^* = μ^* = 0`, the ideal-vapor law, pure-reference matching and chemical equilibrium all
    hold, but Raoult's conclusion `p_i = x_i p_i^*` fails at `i = 0` (left side `1`, right side
    `0`). This reflects the difference between the `0 ln 0 = 0` convention and the physical
    `μ_i → -∞`, `p_i → 0` behavior. -/
theorem raoultLaw_hypotheses_at_zero :
    (∀ i : Fin 2, (0 : ℝ) = (0 : ℝ) + 1 * 1 * Real.log ((1 : ℝ) / 1)) ∧
    (∀ i : Fin 2, (0 : ℝ) = (0 : ℝ)) ∧
    (∀ i : Fin 2, (0 : ℝ) + 1 * 1 * Real.log (zeroX i) = 0) ∧
    ¬ (∀ i : Fin 2, (1 : ℝ) = zeroX i * 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; norm_num
  · intro _; rfl
  · intro i; fin_cases i <;> norm_num [zeroX]
  · intro h
    have h0 := h 0
    norm_num [zeroX] at h0

/-! ### 具体混合实例 / concrete mixing instances -/

/-- 【中文】等摩尔双组元混合物（`R = 1`、`T = 300`）。 [English] Equimolar two-component mixture (`R = 1`, `T = 300`). -/
noncomputable def demoMixture : Mixture (Fin 2) where
  R := 1
  T := 300
  p := 1
  n := fun _ => 1
  R_pos := by norm_num
  T_pos := by norm_num
  p_pos := by norm_num
  n_nonneg := by intro _; norm_num
  n_total_pos := by
    rw [Fin.sum_univ_two]
    norm_num

/-- 【中文】等摩尔混合的混合熵严格为正。 [English] The entropy of equimolar mixing is strictly positive. -/
theorem demoMixture_entropy_pos : 0 < demoMixture.mixingEntropy :=
  demoMixture.mixingEntropy_pos_of_two ⟨0, 1, by decide, by simp [demoMixture], by simp [demoMixture]⟩

/-- 【中文】等摩尔混合的混合 Gibbs 自由能严格为负。
    [English] The Gibbs energy of equimolar mixing is strictly negative. -/
theorem demoMixture_gibbs_neg : demoMixture.mixingGibbs < 0 :=
  demoMixture.mixingGibbs_neg_of_two ⟨0, 1, by decide, by simp [demoMixture], by simp [demoMixture]⟩

/-- 【中文】等摩尔混合熵的具体值 `Δ_mix S = 2 ln 2`（由 `Real.log_inv` 得到，不是数值巧合）。
    [English] Exact value of the equimolar entropy of mixing, `Δ_mix S = 2 ln 2` (obtained via
    `Real.log_inv`, not a numerical coincidence). -/
theorem demoMixture_entropy_eq : demoMixture.mixingEntropy = 2 * Real.log 2 := by
  unfold Mixture.mixingEntropy
  simp only [demoMixture, Mixture.moleFraction, Mixture.nTotal]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- 【中文】单组元（退化）混合物：`n = (1, 0)`。 [English] Single-component (degenerate) mixture: `n = (1, 0)`. -/
noncomputable def singleMixture : Mixture (Fin 2) where
  R := 1
  T := 300
  p := 1
  n := fun i => if i = 0 then 1 else 0
  R_pos := by norm_num
  T_pos := by norm_num
  p_pos := by norm_num
  n_nonneg := by
    intro i
    fin_cases i <;> norm_num
  n_total_pos := by
    rw [Fin.sum_univ_two]
    norm_num

/-- 【中文】退化混合的熵为零，说明“至少两个正物质的量”的严格性条件不可去掉。
    [English] The entropy of a degenerate mixture is zero, showing that the strictness
    condition "at least two positive amounts" cannot be dropped. -/
theorem singleMixture_entropy_eq_zero : singleMixture.mixingEntropy = 0 :=
  singleMixture.mixingEntropy_eq_zero_of_single 0 (by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [singleMixture])

/-- 【中文】退化混合的 Gibbs 自由能也为零。
    [English] The Gibbs energy of a degenerate mixture is also zero. -/
theorem singleMixture_gibbs_eq_zero : singleMixture.mixingGibbs = 0 :=
  singleMixture.mixingGibbs_eq_zero_of_single 0 (by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [singleMixture])

end Raoult
