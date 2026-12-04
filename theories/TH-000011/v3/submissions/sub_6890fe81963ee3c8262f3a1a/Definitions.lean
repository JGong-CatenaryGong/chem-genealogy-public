/-
  Reactive-flux theory (TH-000011), definitions.

  A reaction rate can be written as a flux correlation function across a
  dividing surface.  The Theory Card isolates one algebraic point: the signed
  total velocity flux and the one-sided positive velocity flux are different
  functionals, so the identity `signedFlux = 2 * oneSidedFlux` cannot hold in
  general.

  This file fixes the model-level objects used by the card's counterexample.
  Velocities are rational numbers in a common velocity unit; the velocity
  sample is a finite list with unit statistical weight per member, and the
  signed flux contribution of a member is its velocity (forward crossings
  count positively, backward crossings negatively).  No rate constant, no
  Boltzmann factor, and no dividing-surface free energy are introduced here.

  反应流理论（TH-000011）定义文件。

  反应速率可以写成跨分界面的通量关联函数。理论卡只隔离出一个代数要点：
  带符号总速度通量与单向正速度通量是两个不同的泛函，因此恒等式
  `signedFlux = 2 * oneSidedFlux` 一般不成立。

  本文件固定理论卡反例所用的模型层面对象：速度取同一速度单位下的有理数；
  速度样本是有限列表，每个成员的统计权重为 1；成员的带符号通量贡献就是其
  速度（正向穿越计正、反向穿越计负）。这里不引入速率常数、Boltzmann 因子
  或分界面自由能。
-/
import Mathlib.Data.Rat.Defs

namespace ReactiveFlux

/-- A finite sample of reaction-coordinate velocities across a dividing
surface, in units of one common velocity unit.  Every member carries unit
statistical weight.

跨分界面的有限反应坐标速度样本，使用同一速度单位；每个成员携带单位统计权重。 -/
abbrev VelocitySample : Type := List ℚ

/-- Signed flux contribution of one member: unit weight times its signed
velocity.  Forward (positive) crossings contribute positively, backward
(negative) crossings negatively.

单个成员的带符号通量贡献：单位权重乘以其带符号速度。正向（正速度）穿越贡献为正，
反向（负速度）穿越贡献为负。 -/
def fluxContribution (v : ℚ) : ℚ := v

/-- The signed total velocity flux: the sum of all signed contributions.

带符号总速度通量：所有带符号贡献之和。 -/
def signedFlux (vs : VelocitySample) : ℚ := (vs.map fluxContribution).sum

/-- The one-sided positive velocity flux: only members with strictly positive
velocity are retained, and their contributions are summed.

单向正速度通量：只保留速度严格为正的成员，并对它们的贡献求和。 -/
def oneSidedFlux (vs : VelocitySample) : ℚ :=
  ((vs.filter (fun v => decide (0 < v))).map fluxContribution).sum

/-- The symmetric velocity pair `[v, -v]` used by the card's counterexample.
No assumption on the sign of `v` is built into the definition.

理论卡反例所用的对称速度对 `[v, -v]`。定义本身不预设 `v` 的符号。 -/
def symmetricPair (v : ℚ) : VelocitySample := [v, -v]

/-- The disputed general identity `signedFlux = 2 * oneSidedFlux`, stated as a
predicate on a single velocity sample.

被质疑的一般恒等式 `signedFlux = 2 * oneSidedFlux`，作为单个速度样本上的谓词。 -/
def FluxIdentity (vs : VelocitySample) : Prop := signedFlux vs = 2 * oneSidedFlux vs

end ReactiveFlux
