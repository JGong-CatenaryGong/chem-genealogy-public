/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Definitions.lean — 状态空间、共轭变量与基本形式 / state space, conjugate variables, and the fundamental form

  【中文】本模块定义热力学基本关系的形式化载体：
  * `State C`：简单可压缩平衡体系的状态点，由熵 $S$、体积 $V$ 与各组元物质的量
    $n_1,\dots,n_C$ 组成；
  * `temperature`、`pressure`、`chemicalPotential`：按卡片定义，分别取
    $T=(\partial U/\partial S)_{V,n}$、$-p=(\partial U/\partial V)_{S,n}$、
    $\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$。这里偏导数用 Mathlib 的
    Fréchet 导数 `fderiv` 沿坐标方向作用实现；
  * `fundamentalOneForm`：Pfaff 形式 $T\,dS-p\,dV+\sum_i\mu_i\,dn_i$；
  * `ExtendedState C`、`workModeDerivative`、`extendedOneForm`：把一个额外功模式
    （电、磁、表面或重力功的共轭位移 $\xi$）显式加入，用于卡片的“若存在其他功模式
    须加入相应共轭项”这一条；
  * `stateConvention`：复用共享 kernel 的 `ChemLean.Kernel.Units.QuantityConvention`
    记录单位与参考态约定。

  【English】This module fixes the formal carrier of the fundamental thermodynamic relation:
  * `State C`: a state point of a simple compressible equilibrium system, given by entropy
    $S$, volume $V$, and amounts $n_1,\dots,n_C$;
  * `temperature`, `pressure`, `chemicalPotential`: as defined by the card,
    $T=(\partial U/\partial S)_{V,n}$, $-p=(\partial U/\partial V)_{S,n}$, and
    $\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$. The partial derivatives are realized
    through Mathlib's Fréchet derivative `fderiv` applied along coordinate directions;
  * `fundamentalOneForm`: the Pfaffian form $T\,dS-p\,dV+\sum_i\mu_i\,dn_i$;
  * `ExtendedState C`, `workModeDerivative`, `extendedOneForm`: an explicit extra work mode
    (conjugate displacement $\xi$ for electric, magnetic, surface, or gravitational work),
    used for the card's clause that additional work modes require additional conjugate terms;
  * `stateConvention`: records the unit and reference-state convention by reusing the shared
    kernel structure `ChemLean.Kernel.Units.QuantityConvention`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace FUND

/-- 【中文】简单可压缩多组元平衡体系的状态点：熵 $S$、体积 $V$、各组元物质的量
$n_i$。分量投影为 `x.1 = S`、`x.2.1 = V`、`x.2.2 i = n_i`。

[English] A state point of a simple compressible multicomponent equilibrium system:
entropy $S$, volume $V$, and amounts $n_i$. The projections are `x.1 = S`,
`x.2.1 = V`, and `x.2.2 i = n_i`. -/
abbrev State (C : ℕ) : Type := ℝ × ℝ × (Fin C → ℝ)

/-- 【中文】把一个额外功模式（共轭位移 $\xi$）附加到简单可压缩状态上：
`ExtendedState C = State C × ℝ`。例如 $\xi$ 可取电荷、磁化强度、表面积或高度。

[English] A simple compressible state extended by one extra work mode with conjugate
displacement $\xi$: `ExtendedState C = State C × ℝ`. For instance $\xi$ may be charge,
magnetization, surface area, or height. -/
abbrev ExtendedState (C : ℕ) : Type := State C × ℝ

/-- 【中文】状态变量的单位与参考态约定。这里复用共享 kernel 的
`QuantityConvention` 结构：熵、体积与物质的量取 coherent-SI 数值，
参考态为声明的平衡态。

[English] Unit and reference-state convention for the state variables. This reuses the
shared kernel structure `QuantityConvention`: entropy, volume, and amounts are coherent-SI
values, and the reference state is the declared equilibrium state. -/
def stateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "S,V,n"
    unit := "coherent-SI (J/K, m^3, mol)"
    reference := "declared equilibrium state of the simple compressible system" }

/-- 【中文】温度 $T=(\partial U/\partial S)_{V,n}$，实现为 `fderiv` 沿熵方向
$(1,0,0)$ 的取值。

[English] Temperature $T=(\partial U/\partial S)_{V,n}$, realized as the value of `fderiv`
along the entropy direction $(1,0,0)$. -/
noncomputable def temperature {C : ℕ} (U : State C → ℝ) (x : State C) : ℝ :=
  fderiv ℝ U x (1, 0, 0)

/-- 【中文】压力 $p=-(\partial U/\partial V)_{S,n}$，即 $(\partial U/\partial V)$ 的负值。

[English] Pressure $p=-(\partial U/\partial V)_{S,n}$, the negative of the derivative with
respect to volume. -/
noncomputable def pressure {C : ℕ} (U : State C → ℝ) (x : State C) : ℝ :=
  - fderiv ℝ U x (0, 1, 0)

/-- 【中文】组元 `i` 的化学势
$\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$，实现为 `fderiv` 沿第 `i` 个
物质的量方向 $(0,0,\mathrm{e}_i)$ 的取值。

[English] Chemical potential of component `i`,
$\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i}}$, realized as the value of `fderiv`
along the `i`-th amount direction $(0,0,\mathrm{e}_i)$. -/
noncomputable def chemicalPotential {C : ℕ} (U : State C → ℝ) (x : State C)
    (i : Fin C) : ℝ :=
  fderiv ℝ U x (0, 0, Pi.single i 1)

/-- 【中文】热力学基本关系的 Pfaff 形式
$$T\,dS-p\,dV+\sum_{i=1}^{C}\mu_i\,dn_i,$$
在状态 `x` 处作用于状态方向 `v`（即 $(dS,dV,dn)$）。

[English] The Pfaffian form of the fundamental thermodynamic relation
$$T\,dS-p\,dV+\sum_{i=1}^{C}\mu_i\,dn_i,$$
evaluated at the state `x` on the state direction `v` (i.e. $(dS,dV,dn)$). -/
noncomputable def fundamentalOneForm {C : ℕ} (U : State C → ℝ) (x v : State C) : ℝ :=
  temperature U x * v.1 - pressure U x * v.2.1 +
    ∑ i, chemicalPotential U x i * v.2.2 i

/-- 【中文】额外功模式的共轭广义力 $Y=(\partial U/\partial\xi)$，其中 $\xi$ 是
`ExtendedState` 的最后一个坐标。

[English] Generalized conjugate force $Y=(\partial U/\partial\xi)$ of the extra work mode,
where $\xi$ is the last coordinate of `ExtendedState`. -/
noncomputable def workModeDerivative {C : ℕ} (U : ExtendedState C → ℝ)
    (x : ExtendedState C) : ℝ :=
  fderiv ℝ U x (((0 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)), 1)

/-- 【中文】扩展状态上的温度 $T=(\partial U/\partial S)_{V,n,\xi}$。

[English] Temperature on the extended state, $T=(\partial U/\partial S)_{V,n,\xi}$. -/
noncomputable def extendedTemperature {C : ℕ} (U : ExtendedState C → ℝ)
    (x : ExtendedState C) : ℝ :=
  fderiv ℝ U x (((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)), 0)

/-- 【中文】扩展状态上的压力 $p=-(\partial U/\partial V)_{S,n,\xi}$。

[English] Pressure on the extended state, $p=-(\partial U/\partial V)_{S,n,\xi}$. -/
noncomputable def extendedPressure {C : ℕ} (U : ExtendedState C → ℝ)
    (x : ExtendedState C) : ℝ :=
  - fderiv ℝ U x (((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)), 0)

/-- 【中文】扩展状态上的化学势
$\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i},\xi}$。

[English] Chemical potential on the extended state,
$\mu_i=(\partial U/\partial n_i)_{S,V,n_{j\ne i},\xi}$. -/
noncomputable def extendedChemicalPotential {C : ℕ} (U : ExtendedState C → ℝ)
    (x : ExtendedState C) (i : Fin C) : ℝ :=
  fderiv ℝ U x (((0 : ℝ), (0 : ℝ), Pi.single i 1), 0)

/-- 【中文】扩展状态的 Pfaff 形式，比标准形式多出共轭项 $Y\,d\xi$：
$$T\,dS-p\,dV+\sum_{i}\mu_i\,dn_i+Y\,d\xi.$$

[English] The Pfaffian form on the extended state, with the additional conjugate term
$Y\,d\xi$:
$$T\,dS-p\,dV+\sum_{i}\mu_i\,dn_i+Y\,d\xi.$$ -/
noncomputable def extendedOneForm {C : ℕ} (U : ExtendedState C → ℝ)
    (x v : ExtendedState C) : ℝ :=
  extendedTemperature U x * v.1.1 - extendedPressure U x * v.1.2.1 +
    (∑ i, extendedChemicalPotential U x i * v.1.2.2 i) +
    workModeDerivative U x * v.2

end FUND
