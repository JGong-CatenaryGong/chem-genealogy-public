/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Definitions.lean — 模型与定义接口 / model and definition interface

  【中文】本模块定义不对称二抛物线电子转移模型：正力常数 `k_r`（反应物抛物线）与
  `k_p`（产物抛物线）、反应物能量 `reactantEnergy`、产物能量 `productEnergy`、
  过渡态坐标 `tsCoordinate`（卡片公式 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$）、
  对称因子 `symmetryFactor`（卡片读数：过渡态沿反应坐标的位置，故 $\beta = q^‡$），
  以及“`q` 是过渡态”的谓词 `IsTransitionState`（$q\in(0,1)$ 且两条抛物线能量相等）。

  [English] This module defines the asymmetric two-parabola electron-transfer model:
  positive force constants `k_r` (reactant parabola) and `k_p` (product parabola),
  the reactant energy `reactantEnergy`, the product energy `productEnergy`,
  the transition-state coordinate `tsCoordinate` (the card's formula
  $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$), the symmetry factor `symmetryFactor`
  (the card's reading: the position of the transition state along the reaction
  coordinate, so $\beta = q^‡$), and the predicate `IsTransitionState` saying that
  `q` is a transition state ($q\in(0,1)$ and the two parabola energies agree).
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace SymmetryFactor

/-- 【中文】不对称二抛物线电子转移模型。

反应坐标为无量纲坐标，反应物抛物线极小在 `q = 0`、产物抛物线极小在 `q = 1`，
两者极小能量均取为零；`k_r`、`k_p` 分别是反应物、产物的正力常数。
`reactantEnergy` 与 `productEnergy` 是两条抛物线的能量，`tsCoordinate` 是卡片给出的
过渡态坐标公式，`symmetryFactor` 是卡片读数下的对称因子。

[English] Asymmetric two-parabola electron-transfer model.

The reaction coordinate is dimensionless, with the reactant parabola minimum at `q = 0`
and the product parabola minimum at `q = 1`, both at zero minimum energy; `k_r` and `k_p`
are the positive reactant and product force constants. `reactantEnergy` and
`productEnergy` are the two parabola energies, `tsCoordinate` is the card's formula for
the transition-state coordinate, and `symmetryFactor` is the symmetry factor in the
card's reading. -/
structure TwoParabolaModel where
  k_r : ℝ
  k_p : ℝ
  k_r_pos : 0 < k_r
  k_p_pos : 0 < k_p

namespace TwoParabolaModel

/-- 【中文】反应物抛物线能量 $E_r(q) = \frac{1}{2} k_r q^2$，极小在 `q = 0`。

[English] Reactant parabola energy $E_r(q) = \frac{1}{2} k_r q^2$, with minimum at `q = 0`. -/
noncomputable def reactantEnergy (M : TwoParabolaModel) (q : ℝ) : ℝ :=
  M.k_r / 2 * q ^ 2

/-- 【中文】产物抛物线能量 $E_p(q) = \frac{1}{2} k_p (q-1)^2$，极小在 `q = 1`。

[English] Product parabola energy $E_p(q) = \frac{1}{2} k_p (q-1)^2$, with minimum at `q = 1`. -/
noncomputable def productEnergy (M : TwoParabolaModel) (q : ℝ) : ℝ :=
  M.k_p / 2 * (q - 1) ^ 2

/-- 【中文】过渡态坐标 $q^‡ = \dfrac{\sqrt{k_p}}{\sqrt{k_r}+\sqrt{k_p}}$（卡片公式）。
在无量纲反应坐标上，它是两条抛物线的交点位置；`isTransitionState_tsCoordinate` 与
`isTransitionState_unique` 证明它确实是 $(0,1)$ 内唯一的过渡态。

[English] Transition-state coordinate $q^‡ = \dfrac{\sqrt{k_p}}{\sqrt{k_r}+\sqrt{k_p}}$
(the card's formula). On the dimensionless reaction coordinate it is the crossing point
of the two parabolas; `isTransitionState_tsCoordinate` and `isTransitionState_unique`
prove that it is indeed the unique transition state in $(0,1)$. -/
noncomputable def tsCoordinate (M : TwoParabolaModel) : ℝ :=
  Real.sqrt M.k_p / (Real.sqrt M.k_r + Real.sqrt M.k_p)

/-- 【中文】对称因子 $\beta$：卡片读数“过渡态沿反应坐标的位置”，因此定义
$\beta := q^‡$。该定义是被形式化的读数；本工件证明在此读数下 $\beta=1/2$
当且仅当两个力常数相等。

[English] Symmetry factor $\beta$: the card's reading "the position of the transition
state along the reaction coordinate", hence $\beta := q^‡$. This definition is the
reading being formalized; the artifact proves that under this reading $\beta=1/2$ holds
if and only if the two force constants are equal. -/
noncomputable def symmetryFactor (M : TwoParabolaModel) : ℝ :=
  M.tsCoordinate

/-- 【中文】`q` 是过渡态：`q` 位于反应坐标区间 $(0,1)$ 内，且反应物与产物抛物线的
能量在 `q` 处相等（两条抛物线的交点）。

[English] `q` is a transition state: `q` lies in the reaction-coordinate interval
$(0,1)$ and the reactant and product parabola energies agree at `q` (a crossing point
of the two parabolas). -/
def IsTransitionState (M : TwoParabolaModel) (q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ M.reactantEnergy q = M.productEnergy q

end TwoParabolaModel

end SymmetryFactor
