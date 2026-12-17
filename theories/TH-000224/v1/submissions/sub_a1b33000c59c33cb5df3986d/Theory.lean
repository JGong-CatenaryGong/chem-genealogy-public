import Proofs

/-!
# SGM — theory document
-/

namespace SGM

/-- Bundle of the proved statements. -/
structure Bundle where
  gradSq_nonneg : gradSqNonnegStatement
  gradSq_eq_zero_iff : gradSqEqZeroIffStatement
  localMin_isSCF : localMinSCFStatement
  globalMin_isSCF : globalMinSCFStatement
  localMin_gradSq_zero : localMinGradSqZeroStatement
  globalMin_gradSq_zero : globalMinGradSqZeroStatement
  not_localMin_of_H_neg : saddleNotLocalMinStatement
  not_localMax_of_H_pos : saddleNotLocalMaxStatement
  saddle_not_extremum : saddleNotExtremumStatement
  saddle_order_not_universal : saddleOrderNotUniversalStatement

theorem composed_bundle : Bundle :=
  { gradSq_nonneg := fun K M κ => gradSq_nonneg M κ
    gradSq_eq_zero_iff := fun K M κ => gradSq_eq_zero_iff M κ
    localMin_isSCF := fun K M κ h => localMin_isSCF M κ h
    globalMin_isSCF := fun K M κ h => globalMin_isSCF M κ h
    localMin_gradSq_zero := fun K M κ h => localMin_gradSq_zero M κ h
    globalMin_gradSq_zero := fun K M κ h => globalMin_gradSq_zero M κ h
    not_localMin_of_H_neg := fun K M κ hscf hneg => not_localMin_of_H_neg M κ hscf hneg
    not_localMax_of_H_pos := fun K M κ hscf hpos => not_localMax_of_H_pos M κ hscf hpos
    saddle_not_extremum := fun K M κ hscf hs => saddle_not_extremum M κ hscf hs
    saddle_order_not_universal := saddle_order_not_universal }

def theory_summary : String :=
  "SGM（激发态SCF驻点与平方梯度极小化）：在有限维轨道转动空间 `Fin K → ℝ` 上给定电子能量 " ++
  "`E`、轨道梯度 `G` 与 Hessian 二次型 `H κ v`，沿每条直线的链式法则作为显式字段；" ++
  "`J(κ) = ∑ᵢ G(κ)ᵢ²`。证明：`J ≥ 0`；`J(κ)=0 ↔ G(κ)=0`（SCF 驻点恰为 `J` 的零点）；" ++
  "每个局部/全局能量极小点是 SCF 驻点且 `J=0`（沿坐标直线用 Fermat 定理 `IsLocalMin.hasDerivAt_eq_zero`）；" ++
  "在驻点处若 `H κ w<0`（负方向），由一维二阶导数符号引理（`tendsto_slope_zero_right` + `StrictAntiOn`）" ++
  "得该点非局部极小；若 `H κ v>0` 则非局部极大；二阶鞍点既非极小也非极大。驻点性不决定统一鞍点阶数：" ++
  "存在 Hessian 不定（正、负方向并存）的 SCF 驻点，也存在 Hessian 负半定的 SCF 驻点。具体见证：" ++
  "`E(x)=x²/2` 原点为全局极小且 `J=0`；`E(x,y)=(x²−y²)/2` 原点为 SCF 鞍点，`J` 零点集恰为原点，" ++
  "故极小化 `J` 可收敛到非极小的激发态型 SCF 驻点而无需极小化 `E`；`E(x,y)=−(x²+y²)/2` 原点为 SCF 局部极大。" ++
  "不保证选择特定激发态、不保留基态变分上界、不涉及核坐标势能面鞍点分类。" ++
  " / SGM (excited-state SCF stationarity and squared-gradient minimization): on the " ++
  "finite-dimensional orbital-rotation space `Fin K → ℝ` an electronic energy `E`, orbital gradient " ++
  "`G` and Hessian quadratic form `H κ v` are given with the line chain rules as explicit fields; " ++
  "`J(κ) = ∑ᵢ G(κ)ᵢ²`. Proved: `J ≥ 0`; `J(κ)=0 ↔ G(κ)=0` (SCF stationary points are exactly the " ++
  "zeros of `J`); every local/global energy minimum is an SCF stationary point with `J=0` (Fermat's " ++
  "theorem `IsLocalMin.hasDerivAt_eq_zero` along coordinate lines); at a stationary point, `H κ w<0` " ++
  "for some `w` (negative direction) implies the point is not a local minimum, and `H κ v>0` implies " ++
  "it is not a local maximum — both by a one-dimensional second-derivative sign lemma " ++
  "(`tendsto_slope_zero_right` plus `StrictAntiOn`/`StrictMonoOn`); a second-order saddle is neither " ++
  "a local minimum nor a local maximum. Stationarity does not fix a universal saddle order: there " ++
  "are SCF stationary points with indefinite Hessian (positive and negative directions) and SCF " ++
  "stationary points with negative semidefinite Hessian. Concrete witness: for `E(x)=x²/2` the origin " ++
  "is a global minimum with `J=0`; for `E(x,y)=(x²−y²)/2` the origin is an SCF saddle whose `J`-zero " ++
  "set is exactly the origin, so minimizing `J` can converge to a non-minimal excited-type SCF " ++
  "stationary point without minimizing `E`; for `E(x,y)=−(x²+y²)/2` the origin is an SCF local " ++
  "maximum. No guarantee of selecting a particular excited state, no ground-state variational " ++
  "upper-bound property, and no nuclear-coordinate potential-energy-surface saddle classification " ++
  "is claimed."

end SGM
