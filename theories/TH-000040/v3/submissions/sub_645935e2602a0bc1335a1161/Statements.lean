/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Statements.lean — 公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 不对称二抛物线模型中，过渡态坐标 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$
     是 $(0,1)$ 内唯一的过渡态（两条抛物线的交点）
     （`tsCoordinate_isTransitionState`、`tsCoordinate_unique`）；
  2. 对称因子读数 $\beta=1/2$ 等价于 $q^‡=1/2$（`symmetryFactor_eq_half_iff_tsCoordinate_eq_half`，
     因为 $\beta$ 按卡片读数定义为 $q^‡$）；
  3. 主定理：$\beta=1/2$ 当且仅当 $k_r=k_p$（`symmetryFactor_eq_half_iff`）；
  4. 方向性：$q^‡<1/2$ 当且仅当 $k_p<k_r$（`tsCoordinate_lt_half_iff`）。

  [English] This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. in the asymmetric two-parabola model the transition-state coordinate
     $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$ is the unique transition state in $(0,1)$
     (the crossing point of the two parabolas)
     (`tsCoordinate_isTransitionState`, `tsCoordinate_unique`);
  2. the symmetry-factor reading $\beta=1/2$ is equivalent to $q^‡=1/2$
     (`symmetryFactor_eq_half_iff_tsCoordinate_eq_half`, because $\beta$ is defined as
     $q^‡$ in the card's reading);
  3. primary theorem: $\beta=1/2$ if and only if $k_r=k_p$
     (`symmetryFactor_eq_half_iff`);
  4. direction: $q^‡<1/2$ if and only if $k_p<k_r$ (`tsCoordinate_lt_half_iff`).
-/
import Proofs

namespace SymmetryFactor
namespace TwoParabolaModel

/-- 【中文】过渡态坐标 $q^‡$ 是过渡态：位于反应坐标区间 $(0,1)$ 内，且反应物与产物
抛物线能量在 $q^‡$ 处相等（两条抛物线的交点）。

[English] The transition-state coordinate $q^‡$ is a transition state: it lies in the
reaction-coordinate interval $(0,1)$ and the reactant and product parabola energies agree
at $q^‡$ (the crossing point of the two parabolas). -/
theorem tsCoordinate_isTransitionState (M : TwoParabolaModel) :
    M.IsTransitionState M.tsCoordinate :=
  isTransitionState_tsCoordinate M

/-- 【中文】$(0,1)$ 内的过渡态唯一：若 $q\in(0,1)$ 且 $E_r(q)=E_p(q)$，则
$q=q^‡$。

[English] The transition state in $(0,1)$ is unique: if $q\in(0,1)$ and
$E_r(q)=E_p(q)$, then $q=q^‡$. -/
theorem tsCoordinate_unique (M : TwoParabolaModel) {q : ℝ}
    (hq : M.IsTransitionState q) : q = M.tsCoordinate :=
  isTransitionState_unique M hq

/-- 【中文】卡片读数：对称因子 $\beta$ 等于过渡态沿反应坐标的位置 $q^‡$。

[English] The card's reading: the symmetry factor $\beta$ equals the position $q^‡$ of
the transition state along the reaction coordinate. -/
theorem symmetryFactor_eq_tsCoordinate (M : TwoParabolaModel) :
    M.symmetryFactor = M.tsCoordinate := rfl

/-- 【中文】$\beta=1/2$ 等价于 $q^‡=1/2$。因为 $\beta$ 按卡片读数定义为 $q^‡$，
这是定义等价的接口陈述（不是实质定理）。

[English] $\beta=1/2$ is equivalent to $q^‡=1/2$. Since $\beta$ is defined as $q^‡$ in
the card's reading, this is a definitionally equivalent interface statement (not a
substantive theorem). -/
theorem symmetryFactor_eq_half_iff_tsCoordinate_eq_half (M : TwoParabolaModel) :
    M.symmetryFactor = 1 / 2 ↔ M.tsCoordinate = 1 / 2 :=
  Iff.rfl

/-- 【中文】**主定理（对称因子的精确条件）**：对正力常数 $k_r,k_p$ 的不对称二抛物线
模型，对称因子读数 $\beta=1/2$ 当且仅当 $k_r=k_p$。$\beta$ 按卡片读数等于过渡态
坐标 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$；该陈述只是对称特例的代数刻画，
并不声称所有电子转移反应的 $\beta$ 都等于 $1/2$。

[English] **Primary theorem (precise condition for the symmetry factor)**: for the
asymmetric two-parabola model with positive force constants $k_r,k_p$, the symmetry-factor
reading $\beta=1/2$ holds if and only if $k_r=k_p$. Here $\beta$ is the card's reading,
equal to the transition-state coordinate
$q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$; the statement is only an algebraic
characterization of the symmetric special case and does not assert $\beta=1/2$ for all
electron-transfer reactions. -/
theorem symmetryFactor_eq_half_iff (M : TwoParabolaModel) :
    M.symmetryFactor = 1 / 2 ↔ M.k_r = M.k_p := by
  rw [symmetryFactor]
  exact tsCoordinate_eq_half_iff M

/-- 【中文】对称力常数 $k_r=k_p$ 推出 $\beta=1/2$。

[English] Symmetric force constants $k_r=k_p$ imply $\beta=1/2$. -/
theorem symmetryFactor_eq_half_of_forceConstants_eq (M : TwoParabolaModel)
    (h : M.k_r = M.k_p) : M.symmetryFactor = 1 / 2 :=
  (symmetryFactor_eq_half_iff M).2 h

/-- 【中文】$\beta=1/2$ 推出 $k_r=k_p$。

[English] $\beta=1/2$ implies $k_r=k_p$. -/
theorem forceConstants_eq_of_symmetryFactor_eq_half (M : TwoParabolaModel)
    (h : M.symmetryFactor = 1 / 2) : M.k_r = M.k_p :=
  (symmetryFactor_eq_half_iff M).1 h

/-- 【中文】结构无关的显式形式：只假设 $k_r>0$、$k_p>0$，$\beta=1/2$ 当且仅当
$k_r=k_p$，说明主定理没有隐藏模型结构前提。

[English] Structure-free explicit form: assuming only $k_r>0$ and $k_p>0$, $\beta=1/2$
if and only if $k_r=k_p$, showing that the primary theorem hides no model-structure
hypothesis. -/
theorem symmetryFactor_eq_half_iff_explicit (k_r k_p : ℝ)
    (hr : 0 < k_r) (hp : 0 < k_p) :
    (⟨k_r, k_p, hr, hp⟩ : TwoParabolaModel).symmetryFactor = 1 / 2 ↔ k_r = k_p :=
  symmetryFactor_eq_half_iff ⟨k_r, k_p, hr, hp⟩

/-- 【中文】对称因子偏离 $1/2$ 的方向：$\beta<1/2$ 当且仅当 $k_p<k_r$。
（等价地，$k_p>k_r$ 时 $\beta>1/2$，过渡态向产物一侧移动。）

[English] Direction of deviation of the symmetry factor from $1/2$: $\beta<1/2$ if and
only if $k_p<k_r$. (Equivalently, $\beta>1/2$ when $k_p>k_r$, with the transition state
shifted toward the product side.) -/
theorem symmetryFactor_lt_half_iff (M : TwoParabolaModel) :
    M.symmetryFactor < 1 / 2 ↔ M.k_p < M.k_r := by
  rw [symmetryFactor]
  exact tsCoordinate_lt_half_iff M

end TwoParabolaModel
end SymmetryFactor
