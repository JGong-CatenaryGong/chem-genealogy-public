/-
  ChemRelation — Definitions 关系定义模块
  ========================================

  Relation explored / 所探索的关系:
  left endpoint  TH-000018 Mixed Inhibition (混合抑制), namespace `MIX`, version 3;
  right endpoint TH-000022 Uncompetitive Inhibition (反竞争性抑制), namespace
  `UNCOMP`, version 3.

  Both cards state the same algebraic fact from opposite directions: the left
  card declares the mixed-inhibition law `v = V·S/(α·K + β·S)` and identifies
  its uncompetitive case with `α = 1`; the right card declares the uncompetitive
  law `v = V·S/(K + α·S)` and says it is "obtained from the mixed-inhibition law
  with α = 1".  This file fixes the candidate space, the symbol mapping and the
  bridge premise used to compare the two formalizations.

  两张卡片从相反方向陈述同一代数事实：左卡片声明混合抑制速率律
  `v = V·S/(α·K + β·S)`，并把反竞争情形识别为 `α = 1`；右卡片声明反竞争速率律
  `v = V·S/(K + α·S)`，并说明它由混合抑制律取 `α = 1` 得到。本文件固定候选空间、
  符号映射与桥前提。

  Units / 单位: `V` and `v` in mol·L⁻¹·s⁻¹; `K`, `S` in mol·L⁻¹; `α`, `β`, `ρ`
  are dimensionless.  All quantities are bare reals in one coherent molar unit
  system; no unit conversion or activity correction is performed.  The relation
  is purely kinetic.

  No new chemistry is claimed; the file only renames and restricts already
  formalized rate laws. / 本文件不主张新的化学内容，只对已形式化速率律作改名与限制。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring

set_option linter.unusedVariables false

namespace ChemRelation

/-! ## Candidate space / 候选空间 -/

/-- 候选空间（中文）：$(V,K,S,\rho)$ 满足 `0 < V`、`0 < K`、`0 < S`、`0 < ρ`。
    English: The candidate space: `(V,K,S,ρ)` with `0 < V`, `0 < K`, `0 < S`
    and `0 < ρ`.  This is the intersection of the two cards' positivity regions
    after the symbol mapping: `ρ` is simultaneously the left ES factor `β` and
    the right uncompetitive factor `α`. -/
def Candidate (V K S ρ : ℝ) : Prop :=
  0 < V ∧ 0 < K ∧ 0 < S ∧ 0 < ρ

/-- 桥前提 BP1（中文）：左侧游离酶因子取 `α_L = 1`（左卡片声明的反竞争情形），
    左侧 ES 因子取 `β_L = ρ`，而 `ρ` 就是右侧反竞争因子 `α_R`。
    English: Bridge premise BP1: the left free-enzyme factor is `α_L = 1` — the
    left card's declared uncompetitive case — and the left ES factor is
    `β_L = ρ`, where `ρ` is the right uncompetitive factor `α_R`. -/
def bridgePremise (αL βL ρ : ℝ) : Prop :=
  αL = 1 ∧ βL = ρ

/-- 桥前提在规范切片上成立（中文）：`bridgePremise 1 ρ ρ`。
    English: The bridge premise holds on the canonical slice: `bridgePremise 1 ρ ρ`. -/
theorem bridgePremise_holds (ρ : ℝ) : bridgePremise 1 ρ ρ :=
  ⟨rfl, rfl⟩

/-- 候选空间与非负/正性假设的展开（中文）。
    English: Unfolding of the candidate space. -/
theorem candidate_iff {V K S ρ : ℝ} :
    Candidate V K S ρ ↔ 0 < V ∧ 0 < K ∧ 0 < S ∧ 0 < ρ :=
  Iff.rfl

/-! ## Symbol mapping / 符号映射

The mapping sends the right parameter block `(V,K,S,α_R) = (V,K,S,ρ)` to the
left parameter block `(V,K,S,α_L,β_L) = (V,K,S,1,ρ)`.  The `V`, `K`, `S` slots
are shared verbatim (same uninhibited maximum velocity, same Michaelis constant,
same substrate concentration, same coherent molar unit system); the left
free-enzyme factor is fixed at `1`; the left ES factor is identified with the
right uncompetitive factor.
中文：映射把右参数块 `(V,K,S,α_R) = (V,K,S,ρ)` 送到左参数块
`(V,K,S,α_L,β_L) = (V,K,S,1,ρ)`。`V`、`K`、`S` 逐字共享（同一未抑制最大速率、
同一 Michaelis 常数、同一底物浓度、同一摩尔单位制）；左游离酶因子固定为 `1`；
左 ES 因子识别为右反竞争因子。 -/

/-- 左端参数块（中文）：`(V,K,S,α_L,β_L) = (V,K,S,1,ρ)`。
    English: The left parameter block `(V,K,S,α_L,β_L) = (V,K,S,1,ρ)`. -/
def leftParams (V K S ρ : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (V, K, S, 1, ρ)

/-- 右端参数块（中文）：`(V,K,S,α_R) = (V,K,S,ρ)`。
    English: The right parameter block `(V,K,S,α_R) = (V,K,S,ρ)`. -/
def rightParams (V K S ρ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (V, K, S, ρ)

/-- 映射后的左端速率（中文）：`MIX.rate V K S 1 ρ`。
    English: The mapped left rate: `MIX.rate V K S 1 ρ`. -/
noncomputable def leftRate (V K S ρ : ℝ) : ℝ :=
  MIX.rate V K S 1 ρ

/-- 右端卡片级速率（中文）：`UNCOMP.uncompetitiveRate V K S ρ`。
    English: The right card-level rate: `UNCOMP.uncompetitiveRate V K S ρ`. -/
noncomputable def rightRate (V K S ρ : ℝ) : ℝ :=
  UNCOMP.uncompetitiveRate V K S ρ

/-- 映射后的左端表观最大速率（中文）：`MIX.apparentVmax V ρ = V/ρ`。
    English: The mapped left apparent maximum velocity `MIX.apparentVmax V ρ = V/ρ`. -/
noncomputable def leftVmax (V ρ : ℝ) : ℝ :=
  MIX.apparentVmax V ρ

/-- 右端表观最大速率（中文）：`UNCOMP.apparentVmax V ρ = V/ρ`。
    English: The right apparent maximum velocity `UNCOMP.apparentVmax V ρ = V/ρ`. -/
noncomputable def rightVmax (V ρ : ℝ) : ℝ :=
  UNCOMP.apparentVmax V ρ

/-- 映射后的左端表观 Michaelis 常数（中文）：`MIX.apparentKm K 1 ρ = K/ρ`。
    English: The mapped left apparent Michaelis constant
    `MIX.apparentKm K 1 ρ = K/ρ`. -/
noncomputable def leftKm (K ρ : ℝ) : ℝ :=
  MIX.apparentKm K 1 ρ

/-- 右端表观 Michaelis 常数（中文）：`UNCOMP.apparentKm K 1 ρ = K/ρ`。
    English: The right apparent Michaelis constant
    `UNCOMP.apparentKm K 1 ρ = K/ρ`. -/
noncomputable def rightKm (K ρ : ℝ) : ℝ :=
  UNCOMP.apparentKm K 1 ρ

/-- 符号映射把左端的 `V, K, S` 槽位逐字送到右端（中文）。
    English: The symbol mapping sends the left `V, K, S` slots verbatim to the
    right ones. -/
theorem leftParams_projection (V K S ρ : ℝ) :
    leftParams V K S ρ = (V, K, S, 1, ρ) :=
  rfl

/-- 符号映射在 `α_L`、`β_L` 槽位上的取值（中文）。
    English: The symbol mapping on the `α_L`, `β_L` slots. -/
theorem leftParams_factors (V K S ρ : ℝ) :
    (leftParams V K S ρ).2.2.2.1 = 1 ∧ (leftParams V K S ρ).2.2.2.2 = ρ :=
  ⟨rfl, rfl⟩

end ChemRelation
