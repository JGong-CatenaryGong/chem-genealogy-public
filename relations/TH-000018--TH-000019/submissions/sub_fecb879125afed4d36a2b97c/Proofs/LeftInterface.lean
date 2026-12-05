/-
  ChemRelation — left endpoint interface copy.

  Source: TH-000018 v3, submission sub_2fb71d11b4b729bd24c6c4bc,
  repo commit 19a44c32df4d33ad98d58bc7764c6d5adaea3e36.
  Contents: the accepted Definitions / Proofs / Statements / Theory declarations,
  copied verbatim (only the `import` lines removed and merged at the top of this
  file).  Declaration names and signatures are unchanged; nothing is renamed,
  weakened or restated.  This is the endpoint interface the relation analysis
  imports.
-/

import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Mixed Inhibition (TH-000018) — Definitions 混合抑制 — 定义部分
   English: This file declares the mixed-inhibition rate law and its apparent-parameter
   decomposition. All imports of the artifact are collected here.
   中文：本文件声明混合抑制速率律及其表观参数分解，工件的全部 import 集中于此。
   References 参考:
   - Enzyme inhibitor (rate equation passage), https://en.wikipedia.org/wiki/Enzyme_inhibitor
   - Mixed inhibition (Mathematical property section), https://en.wikipedia.org/wiki/Mixed_inhibition -/

namespace MIX

/-- 混合抑制速率：对正参数 `V`、`K`、`S`、`α`、`β`，速率定义为 `v = V·S/(α·K + β·S)`。
    English: The mixed-inhibition rate: for positive parameters `V`, `K`, `S`, `α`, `β`,
    the rate is `v = V·S/(α·K + β·S)`. -/
noncomputable def rate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- 表观最大速率（表观最大速度）：`V_max^app = V/β`。
    English: The apparent maximum velocity: `V_max^app = V/β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- 表观 Michaelis 常数：`K_m^app = α·K/β`。
    English: The apparent Michaelis constant: `K_m^app = α·K/β`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- 标准 Michaelis–Menten 速率形式：`v = V_m·S/(K_m + S)`。
    English: The standard Michaelis–Menten rate form: `v = V_m·S/(K_m + S)`. -/
noncomputable def michaelisMentenRate (Vm Km S : ℝ) : ℝ := Vm * S / (Km + S)

/-- 竞争性抑制速率形式（混合抑制在 `β = 1` 时的特例）：`v = V·S/(α·K + S)`。
    English: The competitive-inhibition rate form (the `β = 1` specialization):
    `v = V·S/(α·K + S)`. -/
noncomputable def competitiveRate (V K S α : ℝ) : ℝ := V * S / (α * K + S)

/-- 反竞争性抑制速率形式（混合抑制在 `α = 1` 时的特例）：`v = V·S/(K + β·S)`。
    English: The uncompetitive-inhibition rate form (the `α = 1` specialization):
    `v = V·S/(K + β·S)`. -/
noncomputable def uncompetitiveRate (V K S β : ℝ) : ℝ := V * S / (K + β * S)

/-- 纯非竞争性抑制速率形式（混合抑制在 `α = β` 时的特例）：`v = (V/β)·S/(K + S)`。
    English: The pure-noncompetitive-inhibition rate form (the `α = β` specialization):
    `v = (V/β)·S/(K + S)`. -/
noncomputable def pureNoncompetitiveRate (V K S β : ℝ) : ℝ := V / β * S / (K + S)

/-- 将混合抑制速率包装为共享 kernel 的 `ChemLean.Kernel.RateLaw` 接口对象。
    English: The mixed-inhibition rate wrapped as a shared-kernel
    `ChemLean.Kernel.RateLaw` interface object. -/
noncomputable def rateLaw (V K α β : ℝ) : ChemLean.Kernel.RateLaw where
  rate := fun S => rate V K S α β
  convention := {
    symbol := "v"
    unit := "mol/(L·s)"
    reference := "mixed inhibition (rapid equilibrium): v = V·S/(α·K + β·S)"
  }

/-- kernel 包装桥接定理：`rateLaw` 接口对象在 `S` 处的速率等于 `MIX.rate`。
    English: Kernel-wrapper bridge: the `rateLaw` interface object evaluated at `S`
    equals `MIX.rate`. -/
theorem rateLaw_rate (V K S α β : ℝ) : (rateLaw V K α β).rate S = rate V K S α β := rfl

end MIX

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

/- Mixed Inhibition (TH-000018) — Statements 混合抑制 — 主定理
   English: Main theorems of the mixed-inhibition artifact. Theorems whose content is the
   card's positivity domain (positivity, saturation, monotonicity, half-maximum) carry
   that domain as explicit hypotheses; hypotheses that mirror the card's domain but are
   not needed by a given algebraic identity are carried with an underscore prefix
   (`_hV`). The competitive, uncompetitive, and pure-noncompetitive identifications are
   stated as one-directional algebraic specializations; no converse is claimed.
   中文：以理论卡正性定义域为内容的定理（正性、饱和、单调、半极大）显式携带该定义域；
   镜像定义域但相应代数恒等式不需要的假设以下划线前缀（`_hV`）携带。竞争性、
   反竞争性与纯非竞争性识别均按单向代数特例陈述，不主张任何反向蕴含。 -/

namespace MIX

/-- 主定理：混合抑制速率等于以其表观参数表达的 Michaelis–Menten 形式，
    `v = V·S/(α·K + β·S) = (V/β)·S/((α/β)·K + S)`，即速率律分别通过两个独立因子
    改变表观 Michaelis 常数与表观最大速率。证明需要消去 `β` 的域代数运算，
    并非定义展开。
    English: Main theorem: the mixed-inhibition rate equals its Michaelis–Menten form with
    apparent parameters, `v = V·S/(α·K + β·S) = (V/β)·S/((α/β)·K + S)`; the rate law
    modifies the apparent Michaelis constant and the apparent maximum velocity through two
    separate factors. The proof requires field algebra cancelling `β` and is not a
    definitional unfolding. -/
theorem rate_eq_apparent (V K S α β : ℝ) (_hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) (hβ : 0 < β) :
    rate V K S α β = michaelisMentenRate (apparentVmax V β) (apparentKm K α β) S := by
  unfold rate michaelisMentenRate apparentVmax apparentKm
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hden : α * K + β * S ≠ 0 := ne_of_gt (add_pos (mul_pos hα hK) (mul_pos hβ hS))
  field_simp

/-- Michaelis–Menten 半极大性质：`v(K_m) = V_m/2`，即 `K_m` 是半饱和底物浓度。
    该引理是主定理组合链的组成部分。
    English: Michaelis–Menten half-maximum property: `v(K_m) = V_m/2`; the Michaelis
    constant is the half-saturation substrate concentration. This lemma is a component
    of the main-theorem composition chain. -/
theorem michaelisMenten_half (Vm Km : ℝ) (hKm : 0 < Km) :
    michaelisMentenRate Vm Km Km = Vm / 2 := by
  unfold michaelisMentenRate
  have hKmne : Km ≠ 0 := ne_of_gt hKm
  have hd : Km + Km ≠ 0 := ne_of_gt (add_pos hKm hKm)
  field_simp
  ring

/-- 半极大性质：在表观 Michaelis 常数处，速率恰为表观最大速率的一半，
    `v(K_m^app) = (V/β)/2`。这给出两个表观参数的运算意义；证明由主定理与
    Michaelis–Menten 半极大引理组合而成。
    English: Half-maximum property: at the apparent Michaelis constant the rate is exactly
    half of the apparent maximum velocity, `v(K_m^app) = (V/β)/2`. This gives the
    operational meaning of both apparent parameters; the proof composes the main theorem
    with the Michaelis–Menten half-maximum lemma. -/
theorem half_max_at_apparentKm (V K α β : ℝ) (hV : 0 < V) (hK : 0 < K) (hα : 0 < α)
    (hβ : 0 < β) :
    rate V K (apparentKm K α β) α β = apparentVmax V β / 2 := by
  have hKm : 0 < apparentKm K α β := div_pos (mul_pos hα hK) hβ
  rw [rate_eq_apparent V K (apparentKm K α β) α β hV hK hKm hα hβ]
  exact michaelisMenten_half (apparentVmax V β) (apparentKm K α β) hKm

/-- 饱和上界：对一切正 `S`，速率严格小于表观最大速率 `V/β`，
    即 `V/β` 是（未达到的）饱和渐近值。证明使用饱和差恒等式。
    English: Saturation bound: for all positive `S`, the rate is strictly below the
    apparent maximum velocity `V/β`, which is thus the (never-attained) saturation
    asymptote. The proof uses the saturation-gap identity. -/
theorem rate_lt_apparentVmax (V K S α β : ℝ) (hV : 0 < V) (hK : 0 < K) (hS : 0 < S)
    (hα : 0 < α) (hβ : 0 < β) :
    rate V K S α β < apparentVmax V β := by
  have hiden : apparentVmax V β - rate V K S α β
      = V * (α * K) / (β * (α * K + β * S)) := by
    unfold apparentVmax rate
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hden : α * K + β * S ≠ 0 := ne_of_gt (add_pos (mul_pos hα hK) (mul_pos hβ hS))
    field_simp
    ring
  refine sub_pos.mp ?_
  rw [hiden]
  have h1 : 0 < V * (α * K) := mul_pos hV (mul_pos hα hK)
  have h2 : 0 < β * (α * K + β * S) := mul_pos hβ (add_pos (mul_pos hα hK) (mul_pos hβ hS))
  exact div_pos h1 h2

/-- 严格单调性：速率关于底物浓度严格递增。证明使用两浓度处的速率差恒等式，
    其右端在 `S₁ < S₂` 时恒正。
    English: Strict monotonicity: the rate is strictly increasing in the substrate
    concentration. The proof uses the rate-difference identity, whose right-hand side is
    positive whenever `S₁ < S₂`. -/
theorem rate_strictMono (V K S₁ S₂ α β : ℝ) (hV : 0 < V) (hK : 0 < K) (hα : 0 < α)
    (hβ : 0 < β) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hS : S₁ < S₂) :
    rate V K S₁ α β < rate V K S₂ α β := by
  have hiden : rate V K S₂ α β - rate V K S₁ α β
      = V * (α * K) * (S₂ - S₁) / ((α * K + β * S₂) * (α * K + β * S₁)) := by
    unfold rate
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hd₁ : α * K + β * S₁ ≠ 0 := ne_of_gt (add_pos (mul_pos hα hK) (mul_pos hβ hS₁))
    have hd₂ : α * K + β * S₂ ≠ 0 := ne_of_gt (add_pos (mul_pos hα hK) (mul_pos hβ hS₂))
    field_simp
    ring
  refine sub_pos.mp ?_
  rw [hiden]
  have hd₁ : 0 < α * K + β * S₁ := add_pos (mul_pos hα hK) (mul_pos hβ hS₁)
  have hd₂ : 0 < α * K + β * S₂ := add_pos (mul_pos hα hK) (mul_pos hβ hS₂)
  have hnum : 0 < V * (α * K) * (S₂ - S₁) :=
    mul_pos (mul_pos hV (mul_pos hα hK)) (sub_pos.mpr hS)
  exact div_pos hnum (mul_pos hd₂ hd₁)

/-- 竞争性特例：`β = 1` 时混合抑制速率退化为竞争性速率形式
    `v = V·S/(α·K + S)`。这是所声明速率律的单向代数特例（不主张反向）。
    English: Competitive specialization: with `β = 1` the mixed-inhibition rate reduces
    to the competitive rate form `v = V·S/(α·K + S)`. This is a one-directional algebraic
    specialization of the declared rate law (no converse is claimed). -/
theorem rate_eq_competitive (V K S α β : ℝ) (hβ : β = 1) :
    rate V K S α β = competitiveRate V K S α := by
  subst hβ
  unfold rate competitiveRate
  norm_num

/-- 反竞争性特例：`α = 1` 时混合抑制速率退化为反竞争性速率形式
    `v = V·S/(K + β·S)`（单向代数特例）。
    English: Uncompetitive specialization: with `α = 1` the mixed-inhibition rate reduces
    to the uncompetitive rate form `v = V·S/(K + β·S)` (one-directional specialization). -/
theorem rate_eq_uncompetitive (V K S α β : ℝ) (hα : α = 1) :
    rate V K S α β = uncompetitiveRate V K S β := by
  subst hα
  unfold rate uncompetitiveRate
  norm_num

/-- 纯非竞争性特例：`α = β` 时混合抑制速率退化为纯非竞争性速率形式
    `v = (V/β)·S/(K + S)`（单向代数特例）。
    English: Pure-noncompetitive specialization: with `α = β` the mixed-inhibition rate
    reduces to the pure-noncompetitive rate form `v = (V/β)·S/(K + S)`
    (one-directional specialization). -/
theorem rate_eq_pureNoncompetitive (V K S α β : ℝ) (hα : α = β) (hβ : 0 < β)
    (hK : 0 < K) (hS : 0 < S) :
    rate V K S α β = pureNoncompetitiveRate V K S β := by
  rw [← hα]
  unfold rate pureNoncompetitiveRate
  have hαpos : 0 < α := by rw [hα]; exact hβ
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hden : α * K + α * S ≠ 0 := ne_of_gt (add_pos (mul_pos hαpos hK) (mul_pos hαpos hS))
  have hKS : K + S ≠ 0 := ne_of_gt (add_pos hK hS)
  field_simp

/-- 竞争性特例的表观参数识别（一）：`β = 1` 时表观最大速率等于 `V`，
    即竞争性抑制不改变表观最大速率。
    English: Competitive apparent-parameter identification (1): with `β = 1` the apparent
    maximum velocity equals `V`; competitive inhibition leaves `V_max` unchanged. -/
theorem competitive_apparentVmax {V β : ℝ} (hβ : β = 1) : apparentVmax V β = V := by
  subst hβ
  unfold apparentVmax
  norm_num

/-- 竞争性特例的表观参数识别（二）：`β = 1` 时表观 Michaelis 常数等于 `α·K`，
    即竞争性抑制将表观 Michaelis 常数放大 `α` 倍。
    English: Competitive apparent-parameter identification (2): with `β = 1` the apparent
    Michaelis constant equals `α·K`; competitive inhibition scales the apparent `K_m`
    by the factor `α`. -/
theorem competitive_apparentKm {K α β : ℝ} (hβ : β = 1) : apparentKm K α β = α * K := by
  subst hβ
  unfold apparentKm
  norm_num

/-- 反竞争性特例的表观参数识别：`α = 1` 时表观 Michaelis 常数等于 `K/β`，
    与表观最大速率 `V/β`（定义所给）按同一因子缩小。
    English: Uncompetitive apparent-parameter identification: with `α = 1` the apparent
    Michaelis constant equals `K/β`, scaled down by the same factor as the apparent
    maximum velocity `V/β` (given by the definition). -/
theorem uncompetitive_apparentKm {K α β : ℝ} (hα : α = 1) : apparentKm K α β = K / β := by
  subst hα
  unfold apparentKm
  norm_num

/-- 纯非竞争性特例的表观参数识别：`α = β` 时表观 Michaelis 常数等于 `K`，
    即纯非竞争性抑制不改变表观 Michaelis 常数（表观最大速率仍为 `V/β`）。
    English: Pure-noncompetitive apparent-parameter identification: with `α = β` the
    apparent Michaelis constant equals `K`; pure-noncompetitive inhibition leaves the
    apparent `K_m` unchanged (the apparent maximum velocity is still `V/β`). -/
theorem pureNoncompetitive_apparentKm {K α β : ℝ} (hα : α = β) (hβ : 0 < β) :
    apparentKm K α β = K := by
  rw [← hα]
  unfold apparentKm
  have hαpos : 0 < α := by rw [hα]; exact hβ
  have hαne : α ≠ 0 := ne_of_gt hαpos
  field_simp

end MIX

/- Mixed Inhibition (TH-000018) — Theory 混合抑制
   Theory card: TH-000018, "Mixed Inhibition"（混合抑制）, version 3, abbreviation MIX.
   Entry file of the formalization artifact: it imports the three content modules
   (`Definitions`, `Proofs`, `Statements`) and carries the human-facing summary.
   入口文件：导入三个内容模块（`Definitions`、`Proofs`、`Statements`），
   并在注释中给出面向读者的总结。 -/

/- Statement (card, English): For positive `V`, `K`, `S`, `α`, and `β`, the
   mixed-inhibition rate is `v = V·S/(α·K + β·S)`. The competitive case is `β = 1`,
   the uncompetitive case is `α = 1`, and the pure noncompetitive case is `α = β`.
   These identifications are algebraic specializations of the declared
   rapid-equilibrium rate law; they do not imply that a real inhibitor must fall into
   one of these ideal categories.

   陈述（理论卡，中文）：对正的 `V`、`K`、`S`、`α`、`β`，混合抑制速率为
   `v = VS/(αK + βS)`。竞争性对应 `β = 1`，反竞争性对应 `α = 1`，纯非竞争性对应
   `α = β`。这些识别只是所声明快速平衡速率律的代数特例，并不意味着实际抑制剂必然
   属于某一理想类别。

   Artifact layout 工件布局:
   - `Definitions.lean` — imports and all declarations: `MIX.rate`,
     `MIX.apparentVmax`, `MIX.apparentKm`, `MIX.michaelisMentenRate`,
     `MIX.competitiveRate`, `MIX.uncompetitiveRate`, `MIX.pureNoncompetitiveRate`,
     the kernel wrapper `MIX.rateLaw` (a `ChemLean.Kernel.RateLaw`) and its
     definitional bridge `MIX.rateLaw_rate`.
   - `Proofs.lean` — auxiliary lemmas (`MIX.denom_pos`, `MIX.rate_pos`,
     `MIX.apparentVmax_pos`, `MIX.apparentKm_pos`, `MIX.michaelisMenten_half`,
     `MIX.apparentVmax_sub_rate`, `MIX.rate_sub_rate`) and the numeric
     nontriviality checks (`MIX.numeric_check_*`).
   - `Statements.lean` — the main theorems, headed by the primary declaration
     `MIX.rate_eq_apparent` (apparent-parameter decomposition of the rate law),
     followed by `MIX.half_max_at_apparentKm`, `MIX.rate_lt_apparentVmax`,
     `MIX.rate_strictMono`, the three specialization theorems
     `MIX.rate_eq_competitive`, `MIX.rate_eq_uncompetitive`,
     `MIX.rate_eq_pureNoncompetitive`, and the apparent-parameter identifications
     `MIX.competitive_apparentVmax`, `MIX.competitive_apparentKm`,
     `MIX.uncompetitive_apparentKm`, `MIX.pureNoncompetitive_apparentKm`.

   Units and conventions 单位与约定:
   `V` (maximum velocity) and `v` (rate) carry units mol/(L·s); `K` (Michaelis
   constant) and `S` (substrate concentration) carry units mol/L; `α` and `β` are
   dimensionless inhibitor factors. The formalization uses real numbers in this
   coherent molar unit system with no unit conversion, activity correction, or
   thermodynamic standard state; the relation is purely kinetic.
   `V`（最大速率）与 `v`（速率）的单位为 mol/(L·s)；`K`（Michaelis 常数）与
   `S`（底物浓度）的单位为 mol/L；`α`、`β` 为无量纲抑制因子。形式化在该统一摩尔
   单位制下使用实数，不作单位换算、活度修正，也不涉及热力学标准态；本关系纯属动力学。

   Scope and non-claims 范围与非主张:
   No new chemistry is claimed by this imported formalization. The competitive,
   uncompetitive, and pure-noncompetitive identifications are one-directional
   parameter specializations of the declared rate law; no converse is proved, and no
   claim is made that a real inhibitor must fall into one of these ideal categories.
   本形式化为导入理论，不主张新的化学内容。竞争性、反竞争性与纯非竞争性识别是所声明
   速率律的单向参数特例；不证明任何反向蕴含，也不主张实际抑制剂必然属于某一理想类别。

   References 参考:
   - Enzyme inhibitor (rate equation passage), https://en.wikipedia.org/wiki/Enzyme_inhibitor
   - Mixed inhibition (Mathematical property section), https://en.wikipedia.org/wiki/Mixed_inhibition -/
