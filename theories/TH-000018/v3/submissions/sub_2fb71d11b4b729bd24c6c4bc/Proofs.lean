import Definitions

/- Mixed Inhibition (TH-000018) — Proofs 混合抑制 — 辅助证明与非平凡性检查
   English: Auxiliary lemmas and nontriviality numeric checks for the mixed-inhibition
   artifact. This section relies only on the declarations of the Definitions section.
   中文：本节只依赖定义部分的声明，包含基础正性引理、饱和差恒等式以及数值非平凡性检查。
   Hypotheses that mirror the card's positivity domain but are not needed by a given
   algebraic identity are carried with an underscore prefix (`_hV`).
   英文说明：镜像理论卡正性定义域、但相应代数恒等式并不需要的假设以下划线前缀（`_hV`）携带。 -/

namespace MIX

/-- 分母正性：当 `K > 0`、`α > 0`、`β > 0`、`S > 0` 时，`α·K + β·S > 0`。
    English: Positivity of the denominator: `α·K + β·S > 0` when `K > 0`, `α > 0`,
    `β > 0`, `S > 0`. -/
theorem denom_pos (K S α β : ℝ) (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hS : 0 < S) :
    0 < α * K + β * S :=
  add_pos (mul_pos hα hK) (mul_pos hβ hS)

/-- 速率正性：正参数下混合抑制速率为正。
    English: Positivity of the rate: the mixed-inhibition rate is positive for positive
    parameters. -/
theorem rate_pos (V K S α β : ℝ) (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) (hβ : 0 < β) :
    0 < rate V K S α β := by
  have hd : 0 < α * K + β * S := denom_pos K S α β hK hα hβ hS
  unfold rate
  exact div_pos (mul_pos hV hS) hd

/-- 表观最大速率为正：`V > 0`、`β > 0` 时 `V/β > 0`。
    English: Positivity of the apparent maximum velocity: `V/β > 0` when `V > 0`,
    `β > 0`. -/
theorem apparentVmax_pos (V β : ℝ) (hV : 0 < V) (hβ : 0 < β) :
    0 < apparentVmax V β :=
  div_pos hV hβ

/-- 表观 Michaelis 常数为正：`K > 0`、`α > 0`、`β > 0` 时 `α·K/β > 0`。
    English: Positivity of the apparent Michaelis constant: `α·K/β > 0` when `K > 0`,
    `α > 0`, `β > 0`. -/
theorem apparentKm_pos (K α β : ℝ) (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) :
    0 < apparentKm K α β :=
  div_pos (mul_pos hα hK) hβ

/-- 饱和差恒等式：`V/β − v = V·(α·K)/(β·(α·K + β·S))`，其右端恒正，给出速率的上界。
    English: Saturation-gap identity: `V/β − v = V·(α·K)/(β·(α·K + β·S))`; the right-hand
    side is positive and yields the upper bound on the rate. -/
theorem apparentVmax_sub_rate (V K S α β : ℝ) (_hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) (hβ : 0 < β) :
    apparentVmax V β - rate V K S α β = V * (α * K) / (β * (α * K + β * S)) := by
  unfold apparentVmax rate
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hden : α * K + β * S ≠ 0 := ne_of_gt (denom_pos K S α β hK hα hβ hS)
  field_simp
  ring

/-- 单调性差恒等式：两底物浓度处速率之差可以写成符号确定的显式表达式。
    English: Monotonicity difference identity: the difference of rates at two substrate
    concentrations has an explicit, sign-definite closed form. -/
theorem rate_sub_rate (V K S₁ S₂ α β : ℝ) (_hV : 0 < V) (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β)
    (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
    rate V K S₂ α β - rate V K S₁ α β
      = V * (α * K) * (S₂ - S₁) / ((α * K + β * S₂) * (α * K + β * S₁)) := by
  unfold rate
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hd₁ : α * K + β * S₁ ≠ 0 := ne_of_gt (denom_pos K S₁ α β hK hα hβ hS₁)
  have hd₂ : α * K + β * S₂ ≠ 0 := ne_of_gt (denom_pos K S₂ α β hK hα hβ hS₂)
  field_simp
  ring

/- 非平凡性数值检查 Nontriviality numeric checks.
   English: Concrete numeric instantiations certifying that the declared laws and
   identifications are non-vacuous; these are computed by `norm_num`, not by definitional
   unfolding of the statements they certify.
   中文：具体数值实例化，证明所声明的速率律与识别非平凡、非退化；由 `norm_num`
   数值计算完成，而不是对待证结论做定义展开。 -/

/-- 数值检查：`V = 6`、`K = 2`、`S = 3`、`α = 2`、`β = 3` 时 `v = 18/13`。
    English: Numeric check: with `V = 6`, `K = 2`, `S = 3`, `α = 2`, `β = 3`, one has
    `v = 18/13`. -/
theorem numeric_check_rate : rate 6 2 3 2 3 = 18 / 13 := by
  norm_num [rate]

/-- 数值检查：主定理的表观参数分解在上述数值下成立（两边都等于 `18/13`）。
    English: Numeric check: the apparent-parameter decomposition of the main theorem holds
    at the same numbers (both sides equal `18/13`). -/
theorem numeric_check_main :
    rate 6 2 3 2 3 = michaelisMentenRate (apparentVmax 6 3) (apparentKm 2 2 3) 3 := by
  norm_num [rate, michaelisMentenRate, apparentVmax, apparentKm]

/-- 数值检查：半极大底物浓度处速率为 `1 = (V/β)/2`（`V = 6`、`β = 3`）。
    English: Numeric check: at the half-maximum substrate concentration the rate equals
    `1 = (V/β)/2` (with `V = 6`, `β = 3`). -/
theorem numeric_check_halfMax : rate 6 2 (apparentKm 2 2 3) 2 3 = 1 := by
  norm_num [rate, apparentKm]

/-- 数值检查：速率严格小于表观最大速率（`18/13 < 2`）。
    English: Numeric check: the rate is strictly below the apparent maximum velocity
    (`18/13 < 2`). -/
theorem numeric_check_bound : rate 6 2 3 2 3 < apparentVmax 6 3 := by
  norm_num [rate, apparentVmax]

/-- 数值检查：竞争性特例 `v = 18/7`。
    English: Numeric check: the competitive specialization gives `v = 18/7`. -/
theorem numeric_check_competitive : competitiveRate 6 2 3 2 = 18 / 7 := by
  norm_num [competitiveRate]

/-- 数值检查：反竞争性特例 `v = 9/4`。
    English: Numeric check: the uncompetitive specialization gives `v = 9/4`. -/
theorem numeric_check_uncompetitive : uncompetitiveRate 6 2 3 2 = 9 / 4 := by
  norm_num [uncompetitiveRate]

/-- 数值检查：纯非竞争性特例 `v = 9/5`。
    English: Numeric check: the pure-noncompetitive specialization gives `v = 9/5`. -/
theorem numeric_check_pureNoncompetitive : pureNoncompetitiveRate 6 2 3 2 = 9 / 5 := by
  norm_num [pureNoncompetitiveRate]

/-- 数值检查：竞争性与纯非竞争性特例在相同参数下给出不同速率，特例识别非退化。
    English: Numeric check: the competitive and pure-noncompetitive specializations give
    different rates at the same parameters, so the case identifications are non-degenerate. -/
theorem numeric_check_cases_distinct :
    competitiveRate 6 2 3 2 ≠ pureNoncompetitiveRate 6 2 3 2 := by
  norm_num [competitiveRate, pureNoncompetitiveRate]

end MIX
