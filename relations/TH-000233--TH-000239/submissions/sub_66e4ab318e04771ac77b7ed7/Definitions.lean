/-
  Relation between TH-000233 (DECAYID: structural identifiability of an
  ordered two-exponential fluorescence decay) and TH-000239 (EXCIMERKIN:
  dynamic excimer formation and delayed long-wavelength emission).

  The formal bridge studied here is the *trace-level* comparison of the left
  ordered two-exponential signal `DECAYID.trace` with two right-hand population
  combinations:

  * `totalExcitedPopulation r = N_M + N_D` (the total excited-state
    population of the irreversible two-state model);
  * `excimerNontotal`'s underlying `excimerPopulationNondeg` / `-Deg` (the
    excimer channel alone).

  The direct excimer channel has zero initial value and positive initial slope,
  whereas every left-admissible trace has positive initial value and negative
  initial slope; it therefore cannot be identified with a left-admissible
  trace.  The total population, by contrast, becomes a left-admissible ordered
  two-exponential exactly when the monomer loss dominates the excimer loss
  (`k_D < k_M`).  The map `totalOnLeft` and its partial inverse `rightOfLeft`
  record the parameter-level bridge.

  关系：TH-000233（DECAYID：有序双指数荧光衰减的结构可识别性）与
  TH-000239（EXCIMERKIN：动态激基缔合物形成与延迟长波发射）。

  这里研究的形式桥是左有序双指数信号 `DECAYID.trace` 与右两项布居组合的
  轨迹层比较：

  * `totalExcitedPopulation r = N_M + N_D`（不可逆两态模型的总激发态布居）；
  * `excimerOnLeft` 所表示的单个激基缔合物通道（`excimerPopulationNondeg` /
    `excimerPopulationDeg`）。

  单个激基缔合物通道初值为零、初始斜率为正，而任一左可容许轨迹初值为正、
  初始斜率为负，故不能与左可容许轨迹相同。总布居则恰在单体损失占优
  （`k_D < k_M`）时成为左可容许有序双指数。映射 `totalOnLeft` 及其部分逆
  `rightOfLeft` 记录参数层桥。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ChemRelation

open DECAYID EXCIMERKIN

noncomputable section

/-- The four positive parameters of the right-hand irreversible two-state model,
    bundled for the bridge maps.

    右工件不可逆两态模型的四个正参数，打包用于桥映射。 -/
structure RightParams where
  N0 : ℝ
  kM : ℝ
  kfM : ℝ
  kD : ℝ

/-- The formation-enhanced monomer decay rate `Γ = k_M + k_f[M]` of a bundled
    right-hand parameter record.

    打包右参数的生成增强单体衰减速率 `Γ = k_M + k_f[M]`。 -/
def gammaOf (r : RightParams) : ℝ := EXCIMERKIN.gamma r.kM r.kfM

/-- Total excited-state population `N_M(t) + N_D(t)` in the nondegenerate
    branch.

    非简并分支的总激发态布居 `N_M(t) + N_D(t)`。 -/
def totalExcitedPopulation (r : RightParams) (t : ℝ) : ℝ :=
  EXCIMERKIN.monomerPopulation r.N0 r.kM r.kfM t +
    EXCIMERKIN.excimerPopulationNondeg r.N0 r.kM r.kfM r.kD t

/-- Total excited-state population in the degenerate branch `Γ = k_D`.

    简并分支 `Γ = k_D` 的总激发态布居。 -/
def totalExcitedPopulationDeg (r : RightParams) (t : ℝ) : ℝ :=
  EXCIMERKIN.monomerPopulation r.N0 r.kM r.kfM t +
    EXCIMERKIN.excimerPopulationDeg r.N0 r.kfM (gammaOf r) t

/-- Bridge parameter condition `k_D < k_M`.  On it, the total population has
    positive slow coefficient and positive fast coefficient when `Γ > k_D`;
    equivalently it is left-admissible.  If `k_D ≥ k_M`, the fast coefficient
    is nonpositive (zero at `k_M = k_D`), so the left admissibility premise
    fails.

    桥参数条件 `k_D < k_M`。在其上且 `Γ > k_D` 时，总布居的慢系数与快系数均
    为正，等价于左可容许性；若 `k_D ≥ k_M`，快系数非正（`k_M = k_D` 时为零），
    左可容许前提失效。 -/
def PositiveTotalBridge (r : RightParams) : Prop := r.kD < r.kM

/-- Ordered two-exponential record obtained from a right-hand total population.
    The branch is selected by the ordering of `k_D` and `Γ`; at `Γ = k_D` the
    denominator vanishes and this map is not used.

    由右工件总布居得到的有序双指数记录。分支由 `k_D` 与 `Γ` 的次序选择；
    `Γ = k_D` 时分母为零，不使用此映射。 -/
def totalOnLeft (r : RightParams) : DECAYID.TwoExp :=
  if _h : r.kD < gammaOf r then
    { af := r.N0 * (r.kM - r.kD) / (gammaOf r - r.kD)
      as := r.N0 * r.kfM / (gammaOf r - r.kD)
      lf := gammaOf r
      ls := r.kD }
  else
    { af := r.N0 * r.kfM / (gammaOf r - r.kD)
      as := r.N0 * (r.kM - r.kD) / (gammaOf r - r.kD)
      lf := r.kD
      ls := gammaOf r }

/-- Ordered signed two-exponential record representing the *excimer channel
    alone*.  Its fast amplitude is always negative and its slow amplitude is
    always positive.  This records the formula-level similarity with
    `DECAYID.trace` while showing that the left positivity premise fails.

    表示*单个激基缔合物通道*的有序带符号双指数记录。其快振幅恒为负、慢振幅
    恒为正。这记录与 `DECAYID.trace` 的公式层相似性，同时显示左正性前提失效。 -/
def excimerOnLeft (r : RightParams) : DECAYID.TwoExp :=
  if _h : r.kD < gammaOf r then
    { af := -(r.N0 * r.kfM / (gammaOf r - r.kD))
      as := r.N0 * r.kfM / (gammaOf r - r.kD)
      lf := gammaOf r
      ls := r.kD }
  else
    { af := r.N0 * r.kfM / (gammaOf r - r.kD)
      as := -(r.N0 * r.kfM / (gammaOf r - r.kD))
      lf := r.kD
      ls := gammaOf r }

/-- Partial inverse bridge: a right-hand model whose total excited-state
    population equals a given left-admissible ordered two-exponential trace.
    For `p = (a_f, a_s, λ_f, λ_s)` it sets
    `N_0 = a_f + a_s`, `k_D = λ_s`,
    `k_f[M] = a_s (λ_f - λ_s)/(a_f + a_s)`, and
    `k_M = (λ_f a_f + λ_s a_s)/(a_f + a_s)`.

    部分逆桥：其总激发态布居等于给定左可容许有序双指数轨迹的右模型。对
    `p = (a_f, a_s, λ_f, λ_s)` 取
    `N_0 = a_f + a_s`、`k_D = λ_s`、
    `k_f[M] = a_s (λ_f - λ_s)/(a_f + a_s)`、`k_M = (λ_f a_f + λ_s a_s)/(a_f + a_s)`。 -/
def rightOfLeft (p : DECAYID.TwoExp) : RightParams where
  N0 := p.af + p.as
  kM := (p.lf * p.af + p.ls * p.as) / (p.af + p.as)
  kfM := p.as * (p.lf - p.ls) / (p.af + p.as)
  kD := p.ls

end

end ChemRelation
