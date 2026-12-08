/-
  Freely Rotating Chain — characteristic ratio and limit (TH-000133).

  【中文】本模块从端到端闭式得到特征比
  `C_N = ⟨R_N²⟩/(N b²) = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`，
  并证明 `N → ∞` 时 `C_N → (1+μ)/(1-μ)`。极限证明把 `C_N` 写成
  `C_∞ - [2μ/(1-μ)²]·(1-μ^N)/N`，再用 `|μ| < 1` 时 `μ^N → 0`
  与 `1/N → 0` 的乘积给出极限。模块同时给出 `μ = 0` 的自由连接链退化。

  【English】This module derives the characteristic ratio
  `C_N = ⟨R_N²⟩/(N b²) = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`
  from the closed-form end-to-end expression, and proves
  `C_N → (1+μ)/(1-μ)` as `N → ∞`.  The limit proof writes `C_N` as
  `C_∞ - [2μ/(1-μ)²]·(1-μ^N)/N` and uses `μ^N → 0` for `|μ| < 1`
  together with `1/N → 0`.  The module also records the freely jointed
  (`μ = 0`) degeneration.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Proofs.CorrelationSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open Finset
open scoped BigOperators
open Filter

namespace FRC

/-! ### Characteristic ratio / 特征比 -/

/-- 【中文】特征比公式：对 `N ≥ 1`、`b ≠ 0`、`μ ≠ 1`，
`C_N = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`。

[English] Characteristic-ratio formula: for `N ≥ 1`, `b ≠ 0`, `μ ≠ 1`,
`C_N = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`. -/
theorem characteristicRatio_eq (N : ℕ) (b μ : ℝ)
    (hN : 0 < N) (hb : b ≠ 0) (hμ : μ ≠ 1) :
    characteristicRatio N b μ = characteristicRatioFormula N μ := by
  unfold characteristicRatio characteristicRatioFormula
  rw [endToEndVariance_closedForm N b μ hμ]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hb' : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have h1 : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  field_simp

/-- 【中文】极限特征比：若 `b > 0` 且 `|μ| < 1`，则
`C_N → (1+μ)/(1-μ)`。

[English] Limiting characteristic ratio: if `b > 0` and `|μ| < 1`, then
`C_N → (1+μ)/(1-μ)`. -/
theorem characteristicRatio_tendsto (b μ : ℝ) (hb : 0 < b) (hμ : |μ| < 1) :
    Filter.Tendsto (fun N : ℕ => characteristicRatio N b μ) Filter.atTop
      (nhds (limitingCharacteristicRatio μ)) := by
  have hμ1 : μ < 1 := (abs_lt.mp hμ).2
  have h1 : (1 - μ) ≠ 0 := by linarith
  have hpow : Filter.Tendsto (fun N : ℕ => μ ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hμ
  have hnum : Filter.Tendsto (fun N : ℕ => 1 - μ ^ N) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hpow)
  have hquo : Filter.Tendsto (fun N : ℕ => (1 - μ ^ N) / (N : ℝ)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop hnum tendsto_natCast_atTop_atTop
  have hmul : Filter.Tendsto
      (fun N : ℕ => (2 * μ / (1 - μ) ^ 2) * ((1 - μ ^ N) / (N : ℝ)))
      Filter.atTop (nhds ((2 * μ / (1 - μ) ^ 2) * 0)) :=
    tendsto_const_nhds.mul hquo
  have hlim : Filter.Tendsto
      (fun N : ℕ => limitingCharacteristicRatio μ -
        (2 * μ / (1 - μ) ^ 2) * ((1 - μ ^ N) / (N : ℝ))) Filter.atTop
      (nhds (limitingCharacteristicRatio μ - (2 * μ / (1 - μ) ^ 2) * 0)) :=
    tendsto_const_nhds.sub hmul
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : 0 < N := by omega
  have hμne : μ ≠ 1 := by linarith
  rw [characteristicRatio_eq N b μ hNpos (ne_of_gt hb) hμne]
  unfold characteristicRatioFormula limitingCharacteristicRatio
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

/-! ### Freely jointed reduction / 自由连接链退化 -/

/-- 【中文】`μ = 0` 时端到端均方距离退化为自由连接链结果 `N b²`。

[English] At `μ = 0` the mean-square end-to-end distance reduces to the
freely jointed result `N b²`. -/
theorem endToEndVariance_zero_mu (N : ℕ) (b : ℝ) :
    endToEndVariance N b 0 = (N : ℝ) * b ^ 2 := by
  have h := endToEndVariance_finiteSum N b 0
  have hw : weightedCorrelationSum N 0 = 0 := by
    unfold weightedCorrelationSum
    simp
  rw [h, hw]
  ring

/-- 【中文】`μ = 0` 时特征比恒为 `1`（自由连接链）。

[English] At `μ = 0` the characteristic ratio is identically `1`
(freely jointed chain). -/
theorem characteristicRatio_zero_mu (N : ℕ) (b : ℝ)
    (hN : 0 < N) (hb : b ≠ 0) :
    characteristicRatio N b 0 = 1 := by
  rw [characteristicRatio_eq N b 0 hN hb (by norm_num)]
  unfold characteristicRatioFormula
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  field_simp
  ring

/-- 【中文】极限特征比在 `μ = 0` 时为 `1`，与自由连接链一致。

[English] The limiting characteristic ratio at `μ = 0` is `1`, consistent
with the freely jointed chain. -/
theorem limitingCharacteristicRatio_zero : limitingCharacteristicRatio 0 = 1 := by
  unfold limitingCharacteristicRatio
  norm_num

/-! ### Concrete checks / 具体检查 -/

/-- 【中文】两条键的端到端均方距离：`⟨R_2²⟩ = 2b²(1+μ)`。

[English] Mean-square end-to-end distance for two bonds:
`⟨R_2²⟩ = 2b²(1+μ)`. -/
theorem endToEndVariance_two (b μ : ℝ) :
    endToEndVariance 2 b μ = 2 * b ^ 2 * (1 + μ) := by
  have h := endToEndVariance_finiteSum 2 b μ
  have hw : weightedCorrelationSum 2 μ = μ := by
    unfold weightedCorrelationSum
    norm_num
  rw [h, hw]
  ring

/-- 【中文】单键链的特征比为 `1`。

[English] The characteristic ratio of a one-bond chain is `1`. -/
theorem characteristicRatio_one (b μ : ℝ) (hb : b ≠ 0) (hμ : μ ≠ 1) :
    characteristicRatio 1 b μ = 1 := by
  rw [characteristicRatio_eq 1 b μ (by norm_num) hb hμ]
  unfold characteristicRatioFormula
  field_simp
  ring

/-- 【中文】两条键的特征比为 `1 + μ`。

[English] The characteristic ratio for two bonds is `1 + μ`. -/
theorem characteristicRatio_two (b μ : ℝ) (hb : b ≠ 0) (hμ : μ ≠ 1) :
    characteristicRatio 2 b μ = 1 + μ := by
  rw [characteristicRatio_eq 2 b μ (by norm_num) hb hμ]
  unfold characteristicRatioFormula
  field_simp
  ring

end FRC
