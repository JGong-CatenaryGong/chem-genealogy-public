/-
  Theory TH-000086 — Lennard-Jones equilibrium and well-depth relations
  Definitions module.

  The card declares the Lennard-Jones 12-6 pair potential
  `V(r) = 4ε[(σ/r)^12 - (σ/r)^6]` for `r > 0`, `ε > 0`, `σ > 0`, together with
  the equilibrium distance `r_m = 2^(1/6) σ` and the equivalent well-depth
  parametrization `V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]`.

  理论卡 TH-000086 —— Lennard-Jones 平衡距离与势阱深度关系，定义模块。

  理论卡声明 Lennard-Jones 12-6 对势
  `V(r) = 4ε[(σ/r)^12 - (σ/r)^6]`（`r > 0`、`ε > 0`、`σ > 0`），
  以及平衡距离 `r_m = 2^(1/6) σ` 和等价参数化
  `V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]`。

  All quantities are real numbers in the declared coherent unit system: `r`,
  `σ`, `r_m` are lengths and `ε`, `V` are energies.  The identities proved in
  this artifact are algebraic identities of that declared system and perform no
  unit conversion.  The local definitions are provisional because kernel-1.0.0
  has no Lennard-Jones or pair-potential interface.

  所有量均取所声明连贯单位制下的实数：`r`、`σ`、`r_m` 为长度，`ε`、`V`
  为能量。本工件证明的是该单位制下的代数恒等式，不做单位换算。由于
  kernel-1.0.0 没有 Lennard-Jones 或对势接口，这些定义是本地临时定义。
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace LJ

/-- Lennard-Jones 12-6 pair potential
`V(r) = 4ε[(σ/r)^12 - (σ/r)^6]`, exactly as declared by the card.

Lennard-Jones 12-6 对势 `V(r) = 4ε[(σ/r)^12 - (σ/r)^6]`，与理论卡一致。 -/
def V (ε σ r : ℝ) : ℝ := 4 * ε * ((σ / r)^12 - (σ / r)^6)

/-- Equilibrium distance `r_m = 2^(1/6) σ` of the 12-6 potential.

12-6 势的平衡距离 `r_m = 2^(1/6) σ`。 -/
def rm (σ : ℝ) : ℝ := (2 : ℝ) ^ (1/6 : ℝ) * σ

/-- First derivative of `V` at nonzero `r`, in the explicit form
`24ε(σ^6/r^7 - 2σ^12/r^13)`.

`V` 在 `r ≠ 0` 处的一阶导数显式形式 `24ε(σ^6/r^7 - 2σ^12/r^13)`。 -/
def Vderiv (ε σ r : ℝ) : ℝ := 24 * ε * (σ^6 / r^7 - 2 * σ^12 / r^13)

/-- Second derivative of `V` at nonzero `r`, in the explicit form
`24ε(26σ^12/r^14 - 7σ^6/r^8)`.

`V` 在 `r ≠ 0` 处的二阶导数显式形式 `24ε(26σ^12/r^14 - 7σ^6/r^8)`。 -/
def Vsecond (ε σ r : ℝ) : ℝ := 24 * ε * (26 * σ^12 / r^14 - 7 * σ^6 / r^8)

end LJ
