/-
  Freely Rotating Chain — main statements (TH-000133).

  【中文】本文件陈述并证明理论卡片公开的主结果：
  * `frc_main`：有限链端到端求和、闭式、特征比公式与极限的组合定理；
  * `frc_endToEnd_finiteSum`：`⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k)μ^k`；
  * `frc_endToEnd_closedForm`：`⟨R_N²⟩ = Nb²(1+μ)/(1-μ)
    - 2b²μ(1-μ^N)/(1-μ)²`；
  * `frc_characteristicRatio_formula`：`C_N` 的显式公式；
  * `frc_characteristicRatio_limit`：`C_N → (1+μ)/(1-μ)`；
  * `frc_freelyJointed`：`μ = 0` 时退化为自由连接链；
  * `frc_endToEnd_of_correlation`：任意满足卡片关联假设的具体关联矩阵
    与模型定义的桥接。

  【English】This file states and proves the main results exposed by the
  theory card:
  * `frc_main`: the combined finite-chain sum, closed form, characteristic
    ratio, and limit;
  * `frc_endToEnd_finiteSum`: `⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k)μ^k`;
  * `frc_endToEnd_closedForm`: `⟨R_N²⟩ = Nb²(1+μ)/(1-μ)
    - 2b²μ(1-μ^N)/(1-μ)²`;
  * `frc_characteristicRatio_formula`: the explicit `C_N` formula;
  * `frc_characteristicRatio_limit`: `C_N → (1+μ)/(1-μ)`;
  * `frc_freelyJointed`: the `μ = 0` reduction to the freely jointed chain;
  * `frc_endToEnd_of_correlation`: the bridge from any concrete correlation
    matrix satisfying the card's hypothesis to the model definition.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Proofs

open Finset
open scoped BigOperators
open Filter

namespace FRC

/-! ### Primary combined statement / 主组合定理 -/

/-- **Freely rotating chain: exact finite-chain sum, closed form,
characteristic ratio, and limit.**

Let `N` oriented bonds have length `b > 0`, and let `μ = cos θ` with
`|μ| < 1` be the cosine of the angle between successive *oriented* bond
vectors (not its supplement).  Under the freely rotating chain correlation
hypothesis `⟨b_i · b_j⟩ = b² μ^{|i-j|}`, for every `N ≥ 1`:

1. `⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`;
2. `⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`;
3. `C_N = ⟨R_N²⟩/(N b²)
   = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`;
4. `C_N → (1+μ)/(1-μ)` as `N → ∞`.

No torsional correlations, excluded volume, or bond-angle fluctuations are
included; `μ = 0` is the freely jointed chain, treated separately.

**自由旋转链：精确有限链求和、闭式、特征比与极限。**

设 `N` 个有向键的长度为 `b > 0`，`μ = cos θ` 且 `|μ| < 1`，其中 `θ` 是
相邻有向键矢的夹角（不是其补角）。在自由旋转链关联假设
`⟨b_i · b_j⟩ = b² μ^{|i-j|}` 下，对每个 `N ≥ 1`：

1. `⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`；
2. `⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`；
3. `C_N = ⟨R_N²⟩/(N b²)
   = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`；
4. 当 `N → ∞` 时 `C_N → (1+μ)/(1-μ)`。

结果不含扭转关联、排除体积和键角涨落；`μ = 0` 的自由连接链情形另行给出。 -/
theorem frc_main (b μ : ℝ) (hb : 0 < b) (hμ : |μ| < 1) :
    (∀ N : ℕ, 0 < N →
      endToEndVariance N b μ =
        (N : ℝ) * b ^ 2 + 2 * b ^ 2 * weightedCorrelationSum N μ) ∧
    (∀ N : ℕ, 0 < N →
      endToEndVariance N b μ =
        (N : ℝ) * b ^ 2 * (1 + μ) / (1 - μ) -
          2 * b ^ 2 * μ * (1 - μ ^ N) / (1 - μ) ^ 2) ∧
    (∀ N : ℕ, 0 < N →
      characteristicRatio N b μ = characteristicRatioFormula N μ) ∧
    Filter.Tendsto (fun N : ℕ => characteristicRatio N b μ) Filter.atTop
      (nhds (limitingCharacteristicRatio μ)) := by
  have hμne : μ ≠ 1 := by
    have h : μ < 1 := (abs_lt.mp hμ).2
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N _
    exact endToEndVariance_finiteSum N b μ
  · intro N _
    exact endToEndVariance_closedForm N b μ hμne
  · intro N hN
    exact characteristicRatio_eq N b μ hN (ne_of_gt hb) hμne
  · exact characteristicRatio_tendsto b μ hb hμ

/-! ### Individual main results / 各自主结果 -/

/-- **Exact finite-chain end-to-end sum.**
`⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`.

**精确有限链端到端求和。**
`⟨R_N²⟩ = N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`。 -/
theorem frc_endToEnd_finiteSum (N : ℕ) (b μ : ℝ) :
    endToEndVariance N b μ =
      (N : ℝ) * b ^ 2 + 2 * b ^ 2 * weightedCorrelationSum N μ :=
  endToEndVariance_finiteSum N b μ

/-- **Closed-form end-to-end mean square.**
For `μ ≠ 1`, `⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`.

**端到端均方距离的闭式。**
对 `μ ≠ 1`，`⟨R_N²⟩ = Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`。 -/
theorem frc_endToEnd_closedForm (N : ℕ) (b μ : ℝ) (hμ : μ ≠ 1) :
    endToEndVariance N b μ =
      (N : ℝ) * b ^ 2 * (1 + μ) / (1 - μ) -
        2 * b ^ 2 * μ * (1 - μ ^ N) / (1 - μ) ^ 2 :=
  endToEndVariance_closedForm N b μ hμ

/-- **Characteristic-ratio formula.**
For `N ≥ 1`, `b ≠ 0`, and `μ ≠ 1`,
`C_N = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`.

**特征比公式。**
对 `N ≥ 1`、`b ≠ 0`、`μ ≠ 1`，
`C_N = (1+μ)/(1-μ) - 2μ(1-μ^N)/[N(1-μ)²]`。 -/
theorem frc_characteristicRatio_formula (N : ℕ) (b μ : ℝ)
    (hN : 0 < N) (hb : b ≠ 0) (hμ : μ ≠ 1) :
    characteristicRatio N b μ = characteristicRatioFormula N μ :=
  characteristicRatio_eq N b μ hN hb hμ

/-- **Limiting characteristic ratio.**
For `b > 0` and `|μ| < 1`, `C_N → (1+μ)/(1-μ)`.

**极限特征比。**
对 `b > 0` 与 `|μ| < 1`，`C_N → (1+μ)/(1-μ)`。 -/
theorem frc_characteristicRatio_limit (b μ : ℝ) (hb : 0 < b) (hμ : |μ| < 1) :
    Filter.Tendsto (fun N : ℕ => characteristicRatio N b μ) Filter.atTop
      (nhds (limitingCharacteristicRatio μ)) :=
  characteristicRatio_tendsto b μ hb hμ

/-- **Freely jointed reduction.**
At `μ = 0`, for `N ≥ 1` and `b ≠ 0`, `⟨R_N²⟩ = N b²` and `C_N = 1`.

**自由连接链退化。**
在 `μ = 0` 时，对 `N ≥ 1` 与 `b ≠ 0`，`⟨R_N²⟩ = N b²` 且 `C_N = 1`。 -/
theorem frc_freelyJointed (N : ℕ) (b : ℝ) (hN : 0 < N) (hb : b ≠ 0) :
    endToEndVariance N b 0 = (N : ℝ) * b ^ 2 ∧
      characteristicRatio N b 0 = 1 :=
  ⟨endToEndVariance_zero_mu N b, characteristicRatio_zero_mu N b hN hb⟩

/-- **Correlation-hypothesis bridge.**
Any concrete `corr` satisfying `corr i j = b² μ^{|i-j|}` has the same
end-to-end double sum as `endToEndVariance`.

**关联假设桥接。**
任意满足 `corr i j = b² μ^{|i-j|}` 的具体关联矩阵，其端到端双重和等于
`endToEndVariance`。 -/
theorem frc_endToEnd_of_correlation (N : ℕ) (b μ : ℝ)
    (corr : ℕ → ℕ → ℝ)
    (hcorr : ∀ i j, corr i j = b ^ 2 * μ ^ Nat.dist i j) :
    endToEndVarianceOfCorrelation N corr = endToEndVariance N b μ :=
  endToEndVarianceOfCorrelation_frc N b μ corr hcorr

/-- **Finite-chain sum from the explicit correlation hypothesis.**
If a concrete correlation matrix satisfies the card's supposition
`corr i j = b² μ^{|i-j|}`, then its end-to-end double sum has the exact
finite-chain form
`N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`.

**从显式关联假设出发的有限链求和。**
若具体关联矩阵满足卡片假设 `corr i j = b² μ^{|i-j|}`，则其端到端双重和
具有精确有限链形式 `N b² + 2b²∑_{k=1}^{N-1}(N-k) μ^k`。 -/
theorem frc_endToEnd_of_correlation_finiteSum (N : ℕ) (b μ : ℝ)
    (corr : ℕ → ℕ → ℝ)
    (hcorr : ∀ i j, corr i j = b ^ 2 * μ ^ Nat.dist i j) :
    endToEndVarianceOfCorrelation N corr =
      (N : ℝ) * b ^ 2 + 2 * b ^ 2 * weightedCorrelationSum N μ := by
  rw [frc_endToEnd_of_correlation N b μ corr hcorr,
    frc_endToEnd_finiteSum]

/-- **Closed form from the explicit correlation hypothesis.**
Under the same correlation hypothesis and `μ ≠ 1`, the end-to-end double sum
is `Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`.

**从显式关联假设出发的闭式。**
在同一关联假设与 `μ ≠ 1` 下，端到端双重和为
`Nb²(1+μ)/(1-μ) - 2b²μ(1-μ^N)/(1-μ)²`。 -/
theorem frc_endToEnd_of_correlation_closedForm (N : ℕ) (b μ : ℝ)
    (corr : ℕ → ℕ → ℝ)
    (hcorr : ∀ i j, corr i j = b ^ 2 * μ ^ Nat.dist i j) (hμ : μ ≠ 1) :
    endToEndVarianceOfCorrelation N corr =
      (N : ℝ) * b ^ 2 * (1 + μ) / (1 - μ) -
        2 * b ^ 2 * μ * (1 - μ ^ N) / (1 - μ) ^ 2 := by
  rw [frc_endToEnd_of_correlation N b μ corr hcorr,
    frc_endToEnd_closedForm N b μ hμ]

/-! ### Nontriviality checks / 非平凡性检查 -/

/-- **Two-bond check.** `⟨R_2²⟩ = 2b²(1+μ)`.

**两键检查。** `⟨R_2²⟩ = 2b²(1+μ)`。 -/
theorem frc_check_twoBonds (b μ : ℝ) :
    endToEndVariance 2 b μ = 2 * b ^ 2 * (1 + μ) :=
  endToEndVariance_two b μ

/-- **One-bond ratio check.** `C_1 = 1`.

**单键特征比检查。** `C_1 = 1`。 -/
theorem frc_check_oneBond (b μ : ℝ) (hb : b ≠ 0) (hμ : μ ≠ 1) :
    characteristicRatio 1 b μ = 1 :=
  characteristicRatio_one b μ hb hμ

/-- **Two-bond ratio check.** `C_2 = 1 + μ`.

**两键特征比检查。** `C_2 = 1 + μ`。 -/
theorem frc_check_twoBondRatio (b μ : ℝ) (hb : b ≠ 0) (hμ : μ ≠ 1) :
    characteristicRatio 2 b μ = 1 + μ :=
  characteristicRatio_two b μ hb hμ

/-- **Zero-cosine limit check.** `C_∞(0) = 1`.

**零余弦极限检查。** `C_∞(0) = 1`。 -/
theorem frc_check_limitZero : limitingCharacteristicRatio 0 = 1 :=
  limitingCharacteristicRatio_zero

/-- **Concrete numerical check.** For `b = 1` and `μ = 1/2`, the two-bond
characteristic ratio is `3/2`.

**具体数值检查。** 取 `b = 1`、`μ = 1/2`，两键特征比为 `3/2`。 -/
theorem frc_check_numeric : characteristicRatio 2 1 (1 / 2) = 3 / 2 := by
  rw [characteristicRatio_two 1 (1 / 2) (by norm_num) (by norm_num)]
  norm_num

end FRC
