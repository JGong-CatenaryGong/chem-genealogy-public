import ChemLean.Kernel.Kinetics

/-!
# Langmuir 吸附等温式：定义 / Langmuir adsorption isotherm: definitions

Theory card `TH-000044` (version 3) · kernel `kernel-1.0.0` · toolchain `leanprover/lean4:v4.36.0` · Mathlib `v4.36.0`

【中文】本模块只引入理论卡显式给出的数学对象，全部取实数值：
* `Langmuir.theta`：单分子层表面覆盖度 θ(P) = K·P / (1 + K·P)；
* 卡片中的其余量（吸附速率常数 `k_a`、脱附速率常数 `k_d`、平衡常数 `K = k_a / k_d`、压力 `P`、
  覆盖度 `θ`）直接以实数变量出现，不另设本地定义。

速率常数对 `(k_a, k_d)` 及其平衡常数 `K = k_a / k_d > 0` 的 kernel 载体是
`ChemLean.Kernel.PreEquilibriumApprox`（字段 `kForward` / `kReverse` / `K_eq`），在
`Statements.lean` 的实例化定理中复用。

[English] This module introduces only the mathematical objects the theory card states explicitly,
all as real numbers:
* `Langmuir.theta`: the monolayer surface coverage θ(P) = K·P / (1 + K·P);
* the remaining card quantities (adsorption rate constant `k_a`, desorption rate constant `k_d`,
  equilibrium constant `K = k_a / k_d`, pressure `P`, coverage `θ`) occur directly as real
  variables; no local definition is introduced for them.

The kernel carrier of a pair of rate constants `(k_a, k_d)` together with its equilibrium constant
`K = k_a / k_d > 0` is `ChemLean.Kernel.PreEquilibriumApprox` (fields `kForward` / `kReverse` /
`K_eq`); it is reused through the instantiation theorems in `Statements.lean`.
-/

namespace Langmuir

/--
【中文】单分子层覆盖度 θ(P) = K·P / (1 + K·P)。
`K` 为吸附平衡常数（`K = k_a / k_d`），`P` 为气相压力，二者均为实数；θ 无量纲。

[English] Monolayer fractional surface coverage θ(P) = K·P / (1 + K·P), where `K` is the adsorption
equilibrium constant (`K = k_a / k_d`) and `P` the gas pressure, both real numbers; θ is
dimensionless.
-/
noncomputable def theta (K P : ℝ) : ℝ := K * P / (1 + K * P)

/--
【中文】覆盖度在压力为零处为零：θ(0) = 0。

[English] The coverage vanishes at zero pressure: θ(0) = 0.
-/
@[simp] theorem theta_zero (K : ℝ) : theta K 0 = 0 := by
  unfold theta
  simp

end Langmuir
