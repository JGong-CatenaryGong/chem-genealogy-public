/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  设扩散系数 $D\neq 0$、$\beta>0$ 为逆温度，$V$ 为可微外势，$p>0$ 为可微概率密度。
  Smoluchowski 电流为 $J(x)=-D[p'(x)+\beta p(x)V'(x)]$。对每个 $x$，
  $J(x)=0$ 当且仅当 $p'(x)+\beta p(x)V'(x)=0$，即 $x$ 处的局部细致平衡条件。
  该结论是在可微性和 $D\neq0$ 假设下的一维局部恒等式，并不单独给出全局稳态分布
  或反应速率。

  Theory Card (statement_en):
  Let $D\neq0$ be the diffusion coefficient, $\beta>0$ the inverse thermal
  energy, $V$ a differentiable potential, and $p>0$ a differentiable
  probability density. The Smoluchowski current is
  $J(x)=-D[p'(x)+\beta p(x)V'(x)]$. For every $x$, $J(x)=0$ if and only if
  $p'(x)+\beta p(x)V'(x)=0$, which is the local detailed-balance condition at
  $x$. The result is a local one-dimensional identity under differentiability
  and nonzero-$D$ assumptions; it does not by itself give a global stationary
  distribution or a reaction rate.

  What this module fixes / 本模块固定的模型:
  * `diffusiveCurrent` — the diffusive part $-D\,p'(x)$ (Fick's law).
  * `driftCurrent` — the drift part $-D\,\beta\,p(x)V'(x)$, i.e. density times
    the drift velocity $-D\beta V'(x)$.
  * `current` — the total one-dimensional probability current, defined as the
    sum of the two physical fluxes; `Proofs.Basic.current_eq_smoluchowski`
    proves that it equals the card's closed form
    $-D[p'(x)+\beta p(x)V'(x)]$.
  * `localDetailedBalance` — the card's local condition
    $p'(x)+\beta p(x)V'(x)=0$ at the point $x$, as a proposition.
  * `boltzmannDensity` — the Gibbs/Boltzmann-form density
    $x\mapsto \exp(-\beta V(x))$, used only as a local witness that the
    detailed-balance condition is satisfiable.
  * The five `*Convention` values record the units and reference conventions
    using the shared kernel structure `ChemLean.Kernel.QuantityConvention`.

  Scope / 范围: everything is a pointwise one-dimensional statement about real
  functions on $\mathbb{R}$.  No global stationarity, normalization
  ($\int p=1$), reaction rate, or boundary condition is assumed or claimed;
  see `report.json` (`limitations`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Units` (which transitively provides
  `ChemLean.Kernel.Dimensions`).
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Smoluchowski

open ChemLean.Kernel

/-! ### Unit and reference conventions / 单位与参考态约定 -/

/-- Unit convention for the diffusion coefficient: $D$ in $\mathrm{m^2\,s^{-1}}$
in coherent SI. -/
def diffusionConvention : QuantityConvention :=
  { symbol := "D"
    unit := "m^2/s"
    reference := "coherent SI; one-dimensional diffusion coefficient" }

/-- Unit convention for the inverse thermal energy: $\beta$ in $\mathrm{J^{-1}}$
in coherent SI. -/
def inverseTemperatureConvention : QuantityConvention :=
  { symbol := "β"
    unit := "1/J"
    reference := "inverse thermal energy β = 1/(k_B T), with k_B the Boltzmann constant" }

/-- Unit convention for the external potential: $V$ in joules per particle in
coherent SI. -/
def potentialConvention : QuantityConvention :=
  { symbol := "V"
    unit := "J"
    reference := "external potential energy per particle; arbitrary additive constant" }

/-- Unit convention for the one-dimensional probability density: $p$ in
$\mathrm{m^{-1}}$ in coherent SI. -/
def densityConvention : QuantityConvention :=
  { symbol := "p"
    unit := "1/m"
    reference := "one-dimensional probability density on R; normalization is not used locally" }

/-- Unit convention for the probability current: $J$ in $\mathrm{s^{-1}}$ in
coherent SI. -/
def currentConvention : QuantityConvention :=
  { symbol := "J"
    unit := "1/s"
    reference := "one-dimensional probability current J(x) = -D[p'(x) + β p(x) V'(x)]" }

/-! ### One-dimensional currents / 一维电流 -/

/-- The diffusive current at `x`, given by Fick's law
$$J_{\mathrm{diff}}(x) = -D\,p'(x).$$ -/
noncomputable def diffusiveCurrent (D : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * deriv p x

/-- The drift current at `x`: the density times the drift velocity
$-D\beta V'(x)$,
$$J_{\mathrm{drift}}(x) = -D\,\beta\,p(x)\,V'(x).$$ -/
noncomputable def driftCurrent (D β : ℝ) (p V : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(D * β * p x * deriv V x)

/-- The total Smoluchowski probability current at `x`, defined as the sum of
the diffusive and drift fluxes.  `Proofs.Basic.current_eq_smoluchowski`
proves that this equals the card's closed form
$$J(x) = -D\left[p'(x) + \beta p(x)V'(x)\right].$$ -/
noncomputable def current (D β : ℝ) (p V : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffusiveCurrent D p x + driftCurrent D β p V x

/-- The local detailed-balance condition at `x`: the derivative of the density
plus $\beta$ times the density times the potential gradient vanishes,
$$p'(x) + \beta p(x)V'(x) = 0.$$ -/
def localDetailedBalance (β : ℝ) (p V : ℝ → ℝ) (x : ℝ) : Prop :=
  deriv p x + β * p x * deriv V x = 0

/-! ### Boltzmann-form density / Boltzmann 形式密度 -/

/-- The Gibbs/Boltzmann-form density $x\mapsto \exp(-\beta V(x))$.  It is used
as an explicit local witness that the detailed-balance condition is
satisfiable; no normalizability or global stationarity is claimed. -/
noncomputable def boltzmannDensity (β : ℝ) (V : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Real.exp (-(β * V x))

end Smoluchowski
