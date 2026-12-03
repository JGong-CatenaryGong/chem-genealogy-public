import Definitions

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
