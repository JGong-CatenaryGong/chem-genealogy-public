/-
  Entry module for the relation between TH-000241 (Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State) and TH-000240 (Two-Site Frenkel Exciton
  Bright and Dark State Selection).

  The relation is a conditional composition (`conditionalComposition`) under
  the explicit bridge premise `ChemRelation.bridgePremise`:

  * the right parallel-dipole selection rules give a bright `+` eigenstate
    with `|μ_+|² = 2|μ|²` and a dark `-` eigenstate with `μ_- = 0`;
  * under the bridge identifying the left constants `(C, μ₀, b)` with the right
    `(κ, μ, μ_±)` and embedding `Fin 3 → ℝ` into `EuclideanSpace ℝ (Fin 3)`,
    the left `Q = 0` rate functional `C ‖μ₀‖²` agrees with `κ |μ|²`, so the
    aligned `+` model has rate `2 × monomerRate` at `Q = 0` and the aligned
    `-` model is Condon-dark (`μ₀ = 0`) with `k_r(0) = 0`;
  * the left Herzberg–Teller theorems then give `k_r(Q) = κ ‖b‖² Q²` for the
    right dark state, strictly positive for `Q ≠ 0`, `b ≠ 0`, and an ensemble
    mean `κ ‖b‖² variance` over a zero-mean environment; positive variance and
    `b ≠ 0` yield a strictly positive mean dark-state rate while the right
    fixed-geometry dark rate stays zero.

  The relation is not model equivalence or result equivalence: the right
  formalization excludes vibronic coupling and has no nuclear coordinate; the
  activation statement is the explicit `Q ≠ 0` / environmental-variance
  extension.  Without the bridge, the sides are distinguishable
  (`ChemRelation.Witness.boundary_bridge_fails`).

  TH-000241（Herzberg–Teller 非 Condon 暗态辐射激活）与 TH-000240（二位点
  Frenkel 激子亮/暗态选择）关系的入口模块。关系为显式桥前提
  `ChemRelation.bridgePremise` 下的条件组合（`conditionalComposition`）。
  右工件平行偶极选择定则给出亮态 `|μ_+|²=2|μ|²` 与暗态 `μ_-=0`；桥前提
  识别左 `(C, μ₀, b)` 与右 `(κ, μ, μ_±)` 并把 `Fin 3 → ℝ` 嵌入
  `EuclideanSpace ℝ (Fin 3)`，于是左 `Q=0` 速率泛函与右 `κ|μ|²` 一致：对齐的
  `+` 模型在 `Q=0` 的速率为 `2×单体速率`，对齐的 `-` 模型为 Condon 暗态且
  `k_r(0)=0`；随后左 Herzberg–Teller 定理给出暗态 `k_r(Q)=κ‖b‖²Q²`，在
  `Q≠0`、`b≠0` 时严格为正，零均值环境平均为 `κ‖b‖² variance`；正方差且
  `b≠0` 时暗态平均速率严格为正，而右固定几何暗态速率仍为零。本关系不是模型
  内等价或结果等价：右工件不含振动耦合与核坐标，激活结论是显式的 `Q≠0`/环境
  方差扩张；桥失效时两侧可区分（`ChemRelation.Witness.boundary_bridge_fails`）。
-/
import Statements
