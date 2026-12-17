import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp

/-!
# 关系定义：二指数归一化桥与符号映射 / Relation definitions: two-exponential normalization bridge and symbol mapping

【中文】本模块只定义把右端 `DECAYID.TwoExp` 的可容许参数嵌入左端
`AIEHET.DecayModel (Fin 2)` 的规范化映射，以及把左端有序二环境模型重新编码为右端
双指数参数的映射；不重新定义任一端理论的对象。

* `ChemRelation.normModel p hp`：把右端可容许参数 `p = (a_f,a_s,λ_f,λ_s)` 映为左端
  两环境模型，权重为 `w_0 = a_f/(a_f+a_s)`、`w_1 = a_s/(a_f+a_s)`，速率为
  `rate 0 = λ_f`、`rate 1 = λ_s`。于是左端归一化发射等于右端轨迹除以
  `a_f+a_s`（见 `ChemRelation.emission_normModel`）。
* `ChemRelation.OrderedTwoEnv M`：左端 `Fin 2` 模型满足速率严格有序且为正，
  即 `0 < M.rate 1` 且 `M.rate 1 < M.rate 0`；这是右端 `DECAYID.Admissible`
  的可容许性在左端二环境模型上的交集条件。
* `ChemRelation.toTwoExp M`：把左端 `Fin 2` 模型的权重与速率重新编码为右端
  双指数参数 `(w_0,w_1,rate 0,rate 1)`。在 `OrderedTwoEnv M` 下该参数可容许，
  且 `DECAYID.trace (toTwoExp M)` 与 `AIEHET.emission M` 逐点相同。
* `ChemRelation.NormalizationBridge p M`：记录规范化符号映射本身。

[English] This module only defines the normalization map embedding a right admissible
`DECAYID.TwoExp` into a left `AIEHET.DecayModel (Fin 2)`, and the re-encoding map from an
ordered left two-environment model back to right two-exponential parameters; it does not
redefine any object of either endpoint theory.

* `ChemRelation.normModel p hp` maps the right admissible parameters `p = (a_f,a_s,λ_f,λ_s)`
  to a left two-environment model with weights `w_0 = a_f/(a_f+a_s)`,
  `w_1 = a_s/(a_f+a_s)` and rates `rate 0 = λ_f`, `rate 1 = λ_s`. The left normalized
  emission is then the right trace divided by `a_f+a_s` (see `ChemRelation.emission_normModel`).
* `ChemRelation.OrderedTwoEnv M` holds when the left `Fin 2` model has strictly ordered
  positive rates, `0 < M.rate 1` and `M.rate 1 < M.rate 0`; this is the intersection
  condition corresponding to right `DECAYID.Admissible` on the left two-environment model.
* `ChemRelation.toTwoExp M` re-encodes the left `Fin 2` weights and rates as the right
  parameters `(w_0,w_1,rate 0,rate 1)`. Under `OrderedTwoEnv M` these parameters are
  admissible and `DECAYID.trace (toTwoExp M)` agrees pointwise with `AIEHET.emission M`.
* `ChemRelation.NormalizationBridge p M` records the normalization symbol mapping itself.
-/

noncomputable section

open Classical
open scoped BigOperators

namespace ChemRelation

/-- 把右端可容许双指数参数嵌入左端二环境有限衰减模型。
    
    Embed the right admissible two-exponential parameters into a left two-environment finite
    local-decay model: weights are the normalized amplitudes and rates are the right rates. -/
noncomputable def normModel (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    AIEHET.DecayModel (Fin 2) where
  w := fun i => if i = 0 then p.af / (p.af + p.as) else p.as / (p.af + p.as)
  w_pos := by
    intro i
    have hS : 0 < p.af + p.as := add_pos hp.1 hp.2.1
    by_cases h : i = 0
    · simp [h, div_pos hp.1 hS]
    · simp [h, div_pos hp.2.1 hS]
  w_sum := by
    have hS : p.af + p.as ≠ 0 := ne_of_gt (add_pos hp.1 hp.2.1)
    rw [Fin.sum_univ_two]
    simp
    field_simp
  rate := fun i => if i = 0 then p.lf else p.ls
  rate_nonneg := by
    intro i
    have hls : 0 < p.ls := hp.2.2.1
    have hlf : 0 < p.lf := lt_trans hls hp.2.2.2
    by_cases h : i = 0
    · simp [h, le_of_lt hlf]
    · simp [h, le_of_lt hls]

/-- 左端二环境模型与右端严格有序正速率参数域的交集条件：
    `0 < λ_s < λ_f`。 -/
def OrderedTwoEnv (M : AIEHET.DecayModel (Fin 2)) : Prop :=
  0 < M.rate 1 ∧ M.rate 1 < M.rate 0

/-- 把左端有序二环境模型重新编码为右端双指数参数：振幅取左端权重，速率取左端速率。 -/
def toTwoExp (M : AIEHET.DecayModel (Fin 2)) : DECAYID.TwoExp where
  af := M.w 0
  as := M.w 1
  lf := M.rate 0
  ls := M.rate 1

/-- 规范化符号映射：右端参数经 `a_f/(a_f+a_s)`、`a_s/(a_f+a_s)` 成为左端权重，
    速率保持不变。 -/
def NormalizationBridge (p : DECAYID.TwoExp) (M : AIEHET.DecayModel (Fin 2)) : Prop :=
  M.w 0 = p.af / (p.af + p.as) ∧
  M.w 1 = p.as / (p.af + p.as) ∧
  M.rate 0 = p.lf ∧
  M.rate 1 = p.ls

end ChemRelation

end
