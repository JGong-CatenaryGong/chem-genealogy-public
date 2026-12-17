/-
  Entry module for the conditional-composition relation between TH-000255
  (AIEHET: Amorphous and Disordered Aggregate Heterogeneous Confinement) and
  TH-000096 (PHASOR: Fluorescence Phasor Universal Semicircle).

  The formal result is `ChemRelation.Result` in `Statements.lean`: on the
  positive-rate bridge domain and for nonnegative modulation frequency, the
  phasor of the left finite heterogeneous emission trace is exactly the right
  intensity-fraction mixture of the component single-exponential phasors, lies
  in the right universal disk, satisfies the right semicircle theorem on the
  homogeneous subclass, lies strictly inside the disk for heterogeneous rates
  with `ω > 0`, and lies on the circle exactly in the homogeneous case when
  `ω > 0`.  It also includes the left curve-criterion equivalences: for
  `ω > 0`, `0 < I''(0)I(0) - (I'(0))²` (`AIEHET.curvature_strict_iff`) holds
  exactly for disk interior, and `I''(0)I(0) - (I'(0))² = 0`
  (`AIEHET.curvature_zero_iff`) exactly for the circle.  The degenerate
  `ω = 0` boundary is recorded explicitly.  Bridge
  lemmas are in `Proofs.lean` and `Definitions.lean`; the interface copies of
  the two accepted artifacts are in `Proofs/LeftInterface.lean` and
  `Proofs/RightInterface.lean`.

  入口模块：TH-000255（AIEHET：无定形与无序聚集体的异质约束）与 TH-000096
  （PHASOR：荧光寿命相量的普适半圆）之间的条件组合关系。形式结果为
  `Statements.lean` 中的 `ChemRelation.Result`：在正速率桥域与非负调制频率下，
  左有限异质发射轨迹的相量恰是各分量单指数相量的右工件强度分数混合，位于右工件
  普适圆盘内，在齐次子类上满足右工件半圆定理，在 `ω > 0` 的异质子类上严格位于
  圆盘内部，且当 `ω > 0` 时恰在圆周上当且仅当模型齐次；并包含左曲率判据等价：
  当 `ω > 0` 时 `0 < I''(0)I(0) - (I'(0))²`（`AIEHET.curvature_strict_iff`）
  恰对应圆盘内部，`I''(0)I(0) - (I'(0))² = 0`（`AIEHET.curvature_zero_iff`）
  恰对应圆周。退化边界 `ω = 0` 被显式记录。桥接引理见 `Definitions.lean` 与 `Proofs.lean`；两个已接受工件的接口副本
  位于 `Proofs/LeftInterface.lean` 与 `Proofs/RightInterface.lean`。
-/
import Definitions
import Proofs
import Statements
