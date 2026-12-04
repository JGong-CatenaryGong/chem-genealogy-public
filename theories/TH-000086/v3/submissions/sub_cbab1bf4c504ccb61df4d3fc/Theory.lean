/-
  Theory TH-000086 — Lennard-Jones Equilibrium and Well-Depth Relations
  Root module.

  The artifact formalizes the card's algebraic and calculus identities for the
  isolated Lennard-Jones 12-6 pair potential: the zero at `σ`, the limit at
  infinity, the unique positive stationary point `r_m = 2^(1/6) σ`, the well
  depth `V(r_m) = -ε`, the positive second derivative there, and the equivalent
  parametrization `V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]`.

  理论卡 TH-000086 —— Lennard-Jones 平衡距离与势阱深度关系，根模块。

  本工件形式化孤立 Lennard-Jones 12-6 对势的理论卡代数与微积分恒等式：
  在 `σ` 处为零、无穷远极限为零、唯一正驻点 `r_m = 2^(1/6) σ`、势阱深度
  `V(r_m) = -ε`、该处二阶导数为正，以及等价参数化
  `V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]`。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No kernel module is imported because kernel-1.0.0 has no pair-potential
  interface; the Lennard-Jones definitions are local provisional definitions.
  未导入 kernel 模块，因为 kernel-1.0.0 没有对势接口；Lennard-Jones 定义是
  本地临时定义。
-/
import Definitions
import Proofs
import Statements
