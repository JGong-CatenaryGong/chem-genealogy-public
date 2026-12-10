/-
  Theory TH-000167 — Noether's Theorem and Conserved Charges from Continuous Symmetry
  Root module.

  理论卡 TH-000167 —— Noether 定理与连续对称性对应的守恒荷，根模块。

  Theory card (English): Noether's theorem assigns a conserved quantity to
  every continuous variational symmetry of an action.  It turns infinitesimal
  invariance into an explicit charge-conservation law and provides the common
  origin of energy, momentum and angular-momentum conservation in mechanics.

  Theory card (Chinese): Noether 定理为作用量的每种连续变分对称性指定一个守恒量。
  它把无穷小不变性转化为显式守恒律，并给出力学中能量、动量和角动量守恒的
  共同来源。

  Main formalized results:

  1. `NOETHER.noether_charge_conserved`: for a Lagrangian `L` on
     `Fin n → ℝ`, a trajectory `q` with velocity `v` satisfying the
     Euler–Lagrange equations, and a time-independent infinitesimal generator
     `X` that is an exact variational symmetry, the Noether charge
     `Q = Σ_i (∂L/∂q̇_i) X_i(q)` satisfies `dQ/dt = 0`.
  2. `NOETHER.translation_symmetry_momentum_conserved`: if
     `Σ_i ∂L/∂q_i = 0`, the constant generator `X = 1` is a symmetry and the
     total canonical momentum `Σ_i ∂L/∂q̇_i` is conserved.
  3. `NOETHER.free_particle_charge_conserved`: the free Lagrangian
     `L = Σ_i q̇_i²` with the straight-line trajectory `q(t) = p + t u`
     provides an explicit non-vacuous conserved charge.
  4. `NOETHER.linear_potential_breaks_translation`: a linear potential with
     nonzero total slope is not translation invariant; the symmetry hypothesis
     is therefore a genuine restriction, not automatic.

  The formalization is local and differential: it works with Fréchet partial
  derivatives and `HasDerivAt`, not with the integral action functional or its
  boundary terms.  This is the standard infinitesimal content of the theorem;
  the omitted integral and quasi-invariance aspects are recorded as premise
  gaps in `report.json`.

  Units.  The theorem is a differential identity in real coordinates; no
  physical unit is fixed.  In SI, `L` is an energy, `∂L/∂q̇_i` a momentum, and
  `Q` the product of a momentum with the generator `X_i`.

  本次形式化的主要结果：

  1. `NOETHER.noether_charge_conserved`：对 `Fin n → ℝ` 上的拉格朗日量 `L`、
     满足 Euler–Lagrange 方程且速度为 `v` 的轨道 `q`，以及精确变分对称的
     不含时无穷小生成元 `X`，Noether 荷
     `Q = Σ_i (∂L/∂q̇_i) X_i(q)` 满足 `dQ/dt = 0`。
  2. `NOETHER.translation_symmetry_momentum_conserved`：若
     `Σ_i ∂L/∂q_i = 0`，则常值生成元 `X = 1` 是对称性，总正则动量
     `Σ_i ∂L/∂q̇_i` 守恒。
  3. `NOETHER.free_particle_charge_conserved`：自由拉格朗日量
     `L = Σ_i q̇_i²` 与直线轨道 `q(t) = p + t u` 给出显式的非空守恒荷。
  4. `NOETHER.linear_potential_breaks_translation`：总斜率非零的线性势不具有
     平移不变性；因此对称性假设是真正的限制，而不是自动成立。

  本形式化是局部微分形式：使用 Fréchet 偏导数与 `HasDerivAt`，而不是积分
  作用量泛函及其边界项。这是定理的标准无穷小内容；省略的积分与准不变性方面
  记录在 `report.json` 的 premise gaps 中。

  单位：定理是实坐标中的微分恒等式，不固定物理单位。在 SI 中，`L` 是能量，
  `∂L/∂q̇_i` 是动量，`Q` 是动量与生成元 `X_i` 的乘积。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements

namespace NOETHER

open scoped BigOperators

end NOETHER
