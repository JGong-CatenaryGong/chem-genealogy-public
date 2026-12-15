/-
Source: theory_no TH-000182, version 1, submission_id sub_dd7da95c737febbade9b5bea.
Faithful interface copy: all declarations, namespaces and signatures from the
accepted right formalization (Definitions.lean, Statements.lean, Proofs.lean)
are preserved unchanged.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-
  Kelvin Curvature Equation for Equilibrium Vapor Pressure — definitions.

  【中文】本文件固定 Kelvin 方程的宏观毛细模型：纯不可压缩液体、理想蒸气、
  球冠（或一般有符号曲率）液-气界面。核心对象是 `KelvinModel`，它打包了
  温度 `T`、表面张力 `gamma`、液体摩尔体积 `Vm`、平面饱和蒸气压 `pInf`
  以及平面参考态下的化学势 `mu0`；化学势函数 `chemicalPotentialLiquid` 与
  `chemicalPotentialVapor` 分别实现不可压缩液体（对压力线性）与理想蒸气
  （对 `log p` 线性）的本构形式，`DropletEquilibrium` 表示液滴的等温
  化学势相等条件。

  【English】This file fixes the macroscopic capillarity model behind the Kelvin
  equation: a pure incompressible liquid in equilibrium with its ideal vapor
  across a spherical (or generally signed-curvature) liquid–vapor interface.
  The central object is `KelvinModel`, bundling the temperature `T`, surface
  tension `gamma`, liquid molar volume `Vm`, planar saturation pressure `pInf`,
  and the chemical potential `mu0` at the planar reference state. The chemical
  potentials `chemicalPotentialLiquid` and `chemicalPotentialVapor` implement
  the incompressible-liquid (linear in pressure) and ideal-vapor (linear in
  `log p`) constitutive forms, and `DropletEquilibrium` is the isothermal
  equality of chemical potentials for a droplet.
-/

namespace Kelvin

open ChemLean.Kernel

noncomputable section

/-- 【中文】纯液体液滴与其理想蒸气平衡的热力学数据。

字段含义：`constants` 为物理常量接口（含气体常量 `R > 0`）；`T` 为温度（K），
`T_pos : 0 < T`；`gamma` 为液-气表面张力（N/m），`gamma_pos : 0 < gamma`；
`Vm` 为液体摩尔体积（m³/mol），`Vm_pos : 0 < Vm`；`pInf` 为平面界面上的
饱和蒸气压（Pa），`pInf_pos : 0 < pInf`；`mu0` 为平面参考态（压力 `pInf`）
下液相与气相的公共化学势（J/mol）。

[English] Thermodynamic data for a pure liquid droplet in equilibrium with its
ideal vapor.

Fields: `constants` is the physical-constants interface (with gas constant
`R > 0`); `T` is the temperature (K) with `T_pos : 0 < T`; `gamma` is the
liquid–vapor surface tension (N/m) with `gamma_pos : 0 < gamma`; `Vm` is the
liquid molar volume (m³/mol) with `Vm_pos : 0 < Vm`; `pInf` is the saturation
vapor pressure over a planar interface (Pa) with `pInf_pos : 0 < pInf`; `mu0`
is the common chemical potential (J/mol) of the two phases at the planar
reference state of pressure `pInf`. -/
structure KelvinModel where
  constants : PhysicalConstants
  T : ℝ
  T_pos : 0 < T
  gamma : ℝ
  gamma_pos : 0 < gamma
  Vm : ℝ
  Vm_pos : 0 < Vm
  pInf : ℝ
  pInf_pos : 0 < pInf
  mu0 : ℝ
  convention : QuantityConvention := {
    symbol := "γ, Vm, p∞, T"
    unit := "N/m, m^3/mol, Pa, K"
    reference := "planar liquid–vapor interface at temperature T"
  }

namespace KelvinModel

/-- 【中文】气体常量与温度之积为正：`R T > 0`。
[English] The product of the gas constant and temperature is positive: `R T > 0`. -/
theorem RT_pos (M : KelvinModel) : 0 < M.constants.R * M.T :=
  mul_pos M.constants.R_pos M.T_pos

/-- 【中文】`R T ≠ 0`。
[English] `R T ≠ 0`. -/
theorem RT_ne_zero (M : KelvinModel) : M.constants.R * M.T ≠ 0 :=
  ne_of_gt M.RT_pos

/-- 【中文】**解包定理**：模型显式携带的正性假设可以被逐条导出，主定理因此
不是无条件断言，而是在这些卡片给定假设下的条件结论。
[English] **Unwrapping theorem**: the positivity assumptions carried explicitly
by the model can be projected one by one, so the main theorem is a conditional
result under these card-given assumptions rather than an unconditional claim. -/
theorem assumptions_hold (M : KelvinModel) :
    0 < M.T ∧ 0 < M.gamma ∧ 0 < M.Vm ∧ 0 < M.pInf ∧ 0 < M.constants.R :=
  ⟨M.T_pos, M.gamma_pos, M.Vm_pos, M.pInf_pos, M.constants.R_pos⟩

end KelvinModel

/-- 【中文】Laplace 压力 `Δp = 2γ/r`（Pa），即凸液滴内部相对外压的压力升高。
[English] Laplace pressure `Δp = 2γ/r` (Pa), the pressure excess inside a
convex droplet relative to the surrounding vapor. -/
def laplacePressure (M : KelvinModel) (r : ℝ) : ℝ :=
  2 * M.gamma / r

/-- 【中文】液滴内部液相压力 `p_l = p∞ + 2γ/r`（Pa）。
[English] Liquid pressure inside a droplet, `p_l = p∞ + 2γ/r` (Pa). -/
def dropletLiquidPressure (M : KelvinModel) (r : ℝ) : ℝ :=
  M.pInf + laplacePressure M r

/-- 【中文】不可压缩液体的化学势 `μ_l(P) = μ0 + Vm (P - p∞)`（J/mol）：
以平面参考态 `P = p∞` 为基准，对压力线性。
[English] Chemical potential of the incompressible liquid,
`μ_l(P) = μ0 + Vm (P - p∞)` (J/mol): linear in pressure, referenced at the
planar state `P = p∞`. -/
def chemicalPotentialLiquid (M : KelvinModel) (P : ℝ) : ℝ :=
  M.mu0 + M.Vm * (P - M.pInf)

/-- 【中文】理想蒸气的化学势 `μ_v(p) = μ0 + R T log(p/p∞)`（J/mol）：
与平面参考态 `p = p∞` 处的液相共存，压力依赖为对数。
[English] Chemical potential of the ideal vapor,
`μ_v(p) = μ0 + R T log(p/p∞)` (J/mol): coexisting with the liquid at the
planar reference state `p = p∞`, with logarithmic pressure dependence. -/
def chemicalPotentialVapor (M : KelvinModel) (p : ℝ) : ℝ :=
  M.mu0 + M.constants.R * M.T * Real.log (p / M.pInf)

/-- 【中文】半径为 `r` 的液滴在蒸气压 `p` 下的等温平衡条件：
液相（压力 `p∞ + 2γ/r`）与气相的化学势相等。
[English] Isothermal equilibrium condition for a droplet of radius `r` at
vapor pressure `p`: equality of the chemical potentials of the liquid (at
pressure `p∞ + 2γ/r`) and the vapor. -/
def DropletEquilibrium (M : KelvinModel) (r p : ℝ) : Prop :=
  chemicalPotentialVapor M p = chemicalPotentialLiquid M (dropletLiquidPressure M r)

/-- 【中文】Kelvin 指数 `2γVm/(r R T)`（无量纲），即 `log(p_r/p∞)` 的预测值。
[English] Kelvin exponent `2γVm/(r R T)` (dimensionless), the predicted value
of `log(p_r/p∞)`. -/
def kelvinExponent (M : KelvinModel) (r : ℝ) : ℝ :=
  2 * M.gamma * M.Vm / (r * M.constants.R * M.T)

/-- 【中文】Kelvin 预测的液滴平衡蒸气压 `p_r = p∞ exp(2γVm/(r R T))`（Pa）。
[English] Kelvin-predicted equilibrium vapor pressure of the droplet,
`p_r = p∞ exp(2γVm/(r R T))` (Pa). -/
def kelvinPressure (M : KelvinModel) (r : ℝ) : ℝ :=
  M.pInf * Real.exp (kelvinExponent M r)

/-- 【中文】有符号曲率下的 Kelvin 指数 `γVmκ/(R T)`（无量纲）；对球滴
`κ = 2/r`，凹液面 `κ < 0`。
[English] Kelvin exponent at signed curvature, `γVmκ/(R T)` (dimensionless);
`κ = 2/r` for a spherical droplet and `κ < 0` for a concave liquid surface. -/
def kelvinExponentKappa (M : KelvinModel) (kappa : ℝ) : ℝ :=
  M.gamma * M.Vm * kappa / (M.constants.R * M.T)

/-- 【中文】有符号曲率下的 Kelvin 蒸气压 `p(κ) = p∞ exp(γVmκ/(R T))`（Pa）。
[English] Kelvin vapor pressure at signed curvature,
`p(κ) = p∞ exp(γVmκ/(R T))` (Pa). -/
def kelvinPressureKappa (M : KelvinModel) (kappa : ℝ) : ℝ :=
  M.pInf * Real.exp (kelvinExponentKappa M kappa)

/-- 【中文】有符号曲率 `κ` 下的等温平衡条件：液相压力为 `p∞ + γκ`（Laplace
压力的曲率形式），其化学势等于蒸气压 `p` 下的气相化学势。
[English] Isothermal equilibrium condition at signed curvature `κ`: the liquid
pressure is `p∞ + γκ` (curvature form of the Laplace pressure), and its
chemical potential equals that of the vapor at pressure `p`. -/
def SignedCurvatureEquilibrium (M : KelvinModel) (kappa p : ℝ) : Prop :=
  chemicalPotentialVapor M p = chemicalPotentialLiquid M (M.pInf + M.gamma * kappa)

end

end Kelvin

/-
  Kelvin Curvature Equation for Equilibrium Vapor Pressure — statements.

  【中文】本文件陈述全部待证命题（均为 `Prop` 值定义），由 `Proofs.lean`
  证明。主声明 `kelvin_equation` 对应 `KelvinEquationStatement`：在凸球滴
  （半径 `r > 0`）与其理想蒸气等温平衡时，
  `log(p_r/p∞) = 2γVm/(rRT)`，等价地 `p_r = p∞ exp(2γVm/(rRT))`，且
  `p_r > p∞`。其余命题覆盖 `r → ∞` 的平面极限、有符号曲率 `κ` 下的一般
  形式及其符号约定（`κ > 0` 升压、`κ < 0` 降压）、球滴一致性 `κ = 2/r`，
  以及模型非空性的具体见证。

  【English】This file states every proposition to be proved (as `Prop`-valued
  definitions), discharged in `Proofs.lean`. The main declaration
  `kelvin_equation` corresponds to `KelvinEquationStatement`: for a convex
  spherical droplet (radius `r > 0`) in isothermal equilibrium with its ideal
  vapor, `log(p_r/p∞) = 2γVm/(rRT)`, equivalently
  `p_r = p∞ exp(2γVm/(rRT))`, and `p_r > p∞`. The remaining statements cover
  the planar limit `r → ∞`, the general signed-curvature form and its sign
  convention (`κ > 0` raises, `κ < 0` lowers the vapor pressure), the droplet
  consistency `κ = 2/r`, and concrete witnesses of non-emptiness.
-/

namespace Kelvin

open ChemLean.Kernel

/-- 【中文】平面共存：在平面参考态 `p∞` 处液相与气相的化学势相等，即
`p∞` 确实是平面饱和蒸气压。
[English] Planar coexistence: at the planar reference state `p∞` the liquid and
vapor chemical potentials coincide, i.e. `p∞` is indeed the planar saturation
vapor pressure. -/
def KelvinPlanarStatement : Prop :=
  ∀ (M : KelvinModel),
    chemicalPotentialVapor M M.pInf = chemicalPotentialLiquid M M.pInf

/-- 【中文】Kelvin 对数关系（球滴）：若 `r > 0`、`p > 0` 且液滴满足等温
化学势相等，则 `log(p/p∞) = 2γVm/(rRT)`。
[English] Kelvin logarithmic relation (droplet): if `r > 0`, `p > 0`, and the
droplet satisfies isothermal chemical-potential equality, then
`log(p/p∞) = 2γVm/(rRT)`. -/
def KelvinLogStatement : Prop :=
  ∀ (M : KelvinModel) {r p : ℝ}, 0 < r → 0 < p →
    DropletEquilibrium M r p → Real.log (p / M.pInf) = kelvinExponent M r

/-- 【中文】平衡蒸气压的指数形式：`p = p∞ exp(2γVm/(rRT))`。
[English] Exponential form of the equilibrium vapor pressure:
`p = p∞ exp(2γVm/(rRT))`. -/
def KelvinPressureStatement : Prop :=
  ∀ (M : KelvinModel) {r p : ℝ}, 0 < r → 0 < p →
    DropletEquilibrium M r p → p = kelvinPressure M r

/-- 【中文】凸液面升压：`p∞ < p`。
[English] Convex-surface pressure elevation: `p∞ < p`. -/
def KelvinPressureGtStatement : Prop :=
  ∀ (M : KelvinModel) {r p : ℝ}, 0 < r → 0 < p →
    DropletEquilibrium M r p → M.pInf < p

/-- 【中文】**主声明**：凸球滴的 Kelvin 方程，同时给出对数关系、指数形式与
`p_r > p∞`。
[English] **Main statement**: the Kelvin equation for a convex spherical
droplet, giving the logarithmic relation, the exponential form, and
`p_r > p∞` together. -/
def KelvinEquationStatement : Prop :=
  ∀ (M : KelvinModel) {r p : ℝ}, 0 < r → 0 < p →
    DropletEquilibrium M r p →
      Real.log (p / M.pInf) = kelvinExponent M r ∧
        p = kelvinPressure M r ∧ M.pInf < p

/-- 【中文】平面极限：若一族蒸气压 `p(r)` 在每个 `r > 0` 处与半径 `r` 的
液滴平衡且取正值，则 `r → ∞` 时 `p(r) → p∞`。
[English] Planar limit: if a family of vapor pressures `p(r)` is positive and in
droplet equilibrium at every `r > 0`, then `p(r) → p∞` as `r → ∞`. -/
def KelvinTendstoStatement : Prop :=
  ∀ (M : KelvinModel) (p : ℝ → ℝ),
    (∀ r, 0 < r → 0 < p r) →
    (∀ r, 0 < r → DropletEquilibrium M r (p r)) →
    Filter.Tendsto p Filter.atTop (nhds M.pInf)

/-- 【中文】有符号曲率的对数关系：`log(p/p∞) = γVmκ/(RT)`。
[English] Logarithmic relation at signed curvature: `log(p/p∞) = γVmκ/(RT)`. -/
def KelvinKappaLogStatement : Prop :=
  ∀ (M : KelvinModel) {kappa p : ℝ}, 0 < p →
    SignedCurvatureEquilibrium M kappa p →
      Real.log (p / M.pInf) = kelvinExponentKappa M kappa

/-- 【中文】有符号曲率的指数形式：`p(κ) = p∞ exp(γVmκ/(RT))`。
[English] Exponential form at signed curvature: `p(κ) = p∞ exp(γVmκ/(RT))`. -/
def KelvinKappaPressureStatement : Prop :=
  ∀ (M : KelvinModel) {kappa p : ℝ}, 0 < p →
    SignedCurvatureEquilibrium M kappa p → p = kelvinPressureKappa M kappa

/-- 【中文】正曲率（凸液面）使蒸气压升高：`0 < κ → p∞ < p(κ)`。
[English] Positive curvature (convex liquid surface) raises the vapor pressure:
`0 < κ → p∞ < p(κ)`. -/
def KelvinKappaPosStatement : Prop :=
  ∀ (M : KelvinModel) {kappa : ℝ}, 0 < kappa →
    M.pInf < kelvinPressureKappa M kappa

/-- 【中文】负曲率（凹液面）使蒸气压降低：`κ < 0 → p(κ) < p∞`。
[English] Negative curvature (concave liquid surface) lowers the vapor pressure:
`κ < 0 → p(κ) < p∞`. -/
def KelvinKappaNegStatement : Prop :=
  ∀ (M : KelvinModel) {kappa : ℝ}, kappa < 0 →
    kelvinPressureKappa M kappa < M.pInf

/-- 【中文】零曲率退化为平面蒸气压：`p(0) = p∞`。
[English] Zero curvature reduces to the planar vapor pressure: `p(0) = p∞`. -/
def KelvinKappaZeroStatement : Prop :=
  ∀ (M : KelvinModel), kelvinPressureKappa M 0 = M.pInf

/-- 【中文】曲率趋于零时蒸气压连续回到平面值：
`κ → 0` 时 `p(κ) → p∞`。
[English] The vapor pressure returns continuously to the planar value as the
curvature vanishes: `p(κ) → p∞` as `κ → 0`. -/
def KelvinKappaTendstoStatement : Prop :=
  ∀ (M : KelvinModel),
    Filter.Tendsto (kelvinPressureKappa M) (nhds 0) (nhds M.pInf)

/-- 【中文】球滴一致性：对 `r ≠ 0`，`κ = 2/r` 的有符号曲率形式与球滴公式
给出同一蒸气压。
[English] Droplet consistency: for `r ≠ 0`, the signed-curvature form at
`κ = 2/r` and the droplet formula give the same vapor pressure. -/
def KelvinDropletKappaStatement : Prop :=
  ∀ (M : KelvinModel) {r : ℝ}, r ≠ 0 →
    kelvinPressure M r = kelvinPressureKappa M (2 / r)

/-- 【中文】有限半径下蒸气压严格偏离平面值：`r > 0 → p_r ≠ p∞`。
[English] At finite radius the vapor pressure deviates strictly from the planar
value: `r > 0 → p_r ≠ p∞`. -/
def KelvinPressureNeStatement : Prop :=
  ∀ (M : KelvinModel) {r : ℝ}, 0 < r → kelvinPressure M r ≠ M.pInf

/-- 【中文】Kelvin 蒸气压恒为正。
[English] The Kelvin vapor pressure is always positive. -/
def KelvinPressurePosStatement : Prop :=
  ∀ (M : KelvinModel) (r : ℝ), 0 < kelvinPressure M r

/-- 【中文】非空性见证：存在一个具体模型与真实液滴态，使平衡条件成立、
`p > p∞`，且 `log(p/p∞) = 2 ≠ 0`（结论不是空真）。
[English] Non-emptiness witness: there is a concrete model and an actual
droplet state satisfying the equilibrium condition with `p > p∞` and
`log(p/p∞) = 2 ≠ 0` (the conclusion is not vacuous). -/
def KelvinWitnessStatement : Prop :=
  ∃ (M : KelvinModel) (r p : ℝ),
    0 < r ∧ 0 < p ∧ DropletEquilibrium M r p ∧ M.pInf < p ∧
      Real.log (p / M.pInf) = 2

/-- 【中文】凹液面见证：存在具体模型与负曲率，使 `p(κ) < p∞`，说明符号确实
反转而不是恒等。
[English] Concave-surface witness: there is a concrete model and a negative
curvature with `p(κ) < p∞`, showing the sign genuinely reverses rather than
being an identity. -/
def KelvinConcaveWitnessStatement : Prop :=
  ∃ (M : KelvinModel) (kappa : ℝ), kappa < 0 ∧
    kelvinPressureKappa M kappa < M.pInf

end Kelvin

/-
  Kelvin Curvature Equation for Equilibrium Vapor Pressure — proofs.

  【中文】本文件证明 `Statements.lean` 中的全部命题。主定理
  `Kelvin.kelvin_equation` 由三部分组成：对数关系
  `log(p/p∞) = 2γVm/(rRT)`、指数形式 `p = p∞ exp(2γVm/(rRT))` 与升压
  `p∞ < p`。证明只使用 `Definitions.lean` 中的本构定义与初等实分析
  （`Real.log`、`Real.exp` 的单调性与连续性），不引入任何额外公理。

  【English】This file proves every proposition stated in `Statements.lean`.
  The main theorem `Kelvin.kelvin_equation` has three parts: the logarithmic
  relation `log(p/p∞) = 2γVm/(rRT)`, the exponential form
  `p = p∞ exp(2γVm/(rRT))`, and the pressure elevation `p∞ < p`. The proofs use
  only the constitutive definitions in `Definitions.lean` and elementary real
  analysis (monotonicity and continuity of `Real.log` and `Real.exp`), with no
  additional axioms.
-/

namespace Kelvin

open ChemLean.Kernel Filter

noncomputable section

/-! ### Elementary positivity / 初等正性 -/

/-- 【中文】Kelvin 指数为正：`r > 0` 时 `2γVm/(rRT) > 0`。
[English] The Kelvin exponent is positive: `2γVm/(rRT) > 0` for `r > 0`. -/
theorem kelvinExponent_pos (M : KelvinModel) {r : ℝ} (hr : 0 < r) :
    0 < kelvinExponent M r := by
  unfold kelvinExponent
  exact div_pos (mul_pos (mul_pos two_pos M.gamma_pos) M.Vm_pos)
    (mul_pos (mul_pos hr M.constants.R_pos) M.T_pos)

/-- 【中文】有符号曲率指数为正：`κ > 0` 时 `γVmκ/(RT) > 0`。
[English] The signed-curvature exponent is positive: `γVmκ/(RT) > 0` for
`κ > 0`. -/
theorem kelvinExponentKappa_pos (M : KelvinModel) {kappa : ℝ} (hκ : 0 < kappa) :
    0 < kelvinExponentKappa M kappa := by
  unfold kelvinExponentKappa
  exact div_pos (mul_pos (mul_pos M.gamma_pos M.Vm_pos) hκ)
    (mul_pos M.constants.R_pos M.T_pos)

/-- 【中文】有符号曲率指数为负：`κ < 0` 时 `γVmκ/(RT) < 0`。
[English] The signed-curvature exponent is negative: `γVmκ/(RT) < 0` for
`κ < 0`. -/
theorem kelvinExponentKappa_neg (M : KelvinModel) {kappa : ℝ} (hκ : kappa < 0) :
    kelvinExponentKappa M kappa < 0 := by
  have hcoef : 0 < M.gamma * M.Vm / (M.constants.R * M.T) :=
    div_pos (mul_pos M.gamma_pos M.Vm_pos) (mul_pos M.constants.R_pos M.T_pos)
  have hmul : (M.gamma * M.Vm / (M.constants.R * M.T)) * kappa < 0 :=
    mul_neg_of_pos_of_neg hcoef hκ
  unfold kelvinExponentKappa
  calc M.gamma * M.Vm * kappa / (M.constants.R * M.T)
      = (M.gamma * M.Vm / (M.constants.R * M.T)) * kappa := by
        field_simp
    _ < 0 := hmul

/-! ### Planar reference state / 平面参考态 -/

/-- 【中文】`p∞` 处液相化学势等于 `μ0`。
[English] The liquid chemical potential at `p∞` equals `μ0`. -/
theorem mu_liquid_planar (M : KelvinModel) :
    chemicalPotentialLiquid M M.pInf = M.mu0 := by
  unfold chemicalPotentialLiquid
  simp

/-- 【中文】`p∞` 处气相化学势等于 `μ0`。
[English] The vapor chemical potential at `p∞` equals `μ0`. -/
theorem mu_vapor_planar (M : KelvinModel) :
    chemicalPotentialVapor M M.pInf = M.mu0 := by
  unfold chemicalPotentialVapor
  rw [div_self (ne_of_gt M.pInf_pos), Real.log_one, mul_zero, add_zero]

/-- 【中文】平面共存命题。
[English] The planar coexistence statement. -/
theorem planar_coexistence : KelvinPlanarStatement := by
  intro M
  rw [mu_vapor_planar M, mu_liquid_planar M]

/-! ### Logarithmic relation / 对数关系 -/

/-- 【中文】**对数关系**：等温化学势相等推出
`log(p/p∞) = 2γVm/(rRT)`。证明把液相压力的 Laplace 增量
`2γ/r` 代入线性化学势，再除以 `RT`。
[English] **Logarithmic relation**: isothermal equality of chemical potentials
yields `log(p/p∞) = 2γVm/(rRT)`. The proof inserts the Laplace pressure
increment `2γ/r` into the linear chemical potential and divides by `RT`. -/
theorem log_relation (M : KelvinModel) {r p : ℝ} (hr : 0 < r) (_hp : 0 < p)
    (heq : DropletEquilibrium M r p) :
    Real.log (p / M.pInf) = kelvinExponent M r := by
  have hRT : 0 < M.constants.R * M.T := M.RT_pos
  have hmain :
      M.constants.R * M.T * Real.log (p / M.pInf) = M.Vm * (2 * M.gamma / r) := by
    have h := heq
    unfold DropletEquilibrium chemicalPotentialVapor chemicalPotentialLiquid
      dropletLiquidPressure laplacePressure at h
    have hsub : M.pInf + 2 * M.gamma / r - M.pInf = 2 * M.gamma / r := by ring
    rw [hsub] at h
    linarith
  have hlog :
      Real.log (p / M.pInf) = M.Vm * (2 * M.gamma / r) / (M.constants.R * M.T) := by
    rw [eq_div_iff (ne_of_gt hRT)]
    rw [mul_comm (Real.log (p / M.pInf)) (M.constants.R * M.T)]
    exact hmain
  rw [hlog]
  unfold kelvinExponent
  field_simp [ne_of_gt hr, ne_of_gt hRT]

/-- 【中文】对数关系命题。
[English] The logarithmic-relation statement. -/
theorem kelvin_log_relation : KelvinLogStatement := by
  intro M r p hr hp heq
  exact log_relation M hr hp heq

/-! ### Exponential form and pressure elevation / 指数形式与升压 -/

/-- 【中文】指数形式：平衡蒸气压等于 `p∞ exp(2γVm/(rRT))`。
[English] Exponential form: the equilibrium vapor pressure equals
`p∞ exp(2γVm/(rRT))`. -/
theorem pressure_eq (M : KelvinModel) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (heq : DropletEquilibrium M r p) :
    p = kelvinPressure M r := by
  have hlog := log_relation M hr hp heq
  have hpos : 0 < p / M.pInf := div_pos hp M.pInf_pos
  have hexp : Real.exp (kelvinExponent M r) = p / M.pInf := by
    rw [← hlog]
    exact Real.exp_log hpos
  unfold kelvinPressure
  rw [hexp]
  field_simp [ne_of_gt M.pInf_pos]

/-- 【中文】指数形式命题。
[English] The exponential-form statement. -/
theorem kelvin_pressure_form : KelvinPressureStatement := by
  intro M r p hr hp heq
  exact pressure_eq M hr hp heq

/-- 【中文】凸液面升压：`p∞ < p`。
[English] Convex-surface pressure elevation: `p∞ < p`. -/
theorem pressure_gt (M : KelvinModel) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (heq : DropletEquilibrium M r p) :
    M.pInf < p := by
  have hlog := log_relation M hr hp heq
  have hc : 0 < kelvinExponent M r := kelvinExponent_pos M hr
  have hexp1 : 1 < Real.exp (kelvinExponent M r) := Real.one_lt_exp_iff.mpr hc
  have hratio : 1 < p / M.pInf := by
    have hexp : Real.exp (kelvinExponent M r) = p / M.pInf := by
      rw [← hlog]
      exact Real.exp_log (div_pos hp M.pInf_pos)
    linarith
  calc M.pInf = M.pInf * 1 := (mul_one M.pInf).symm
    _ < M.pInf * (p / M.pInf) := mul_lt_mul_of_pos_left hratio M.pInf_pos
    _ = p := by field_simp [ne_of_gt M.pInf_pos]

/-- 【中文】升压命题。
[English] The pressure-elevation statement. -/
theorem kelvin_pressure_gt : KelvinPressureGtStatement := by
  intro M r p hr hp heq
  exact pressure_gt M hr hp heq

/-- 【中文】**主定理**：凸球滴的 Kelvin 方程，汇总对数关系、指数形式与
`p_r > p∞`。
[English] **Main theorem**: the Kelvin equation for a convex spherical droplet,
collecting the logarithmic relation, the exponential form, and `p_r > p∞`. -/
theorem kelvin_equation : KelvinEquationStatement := by
  intro M r p hr hp heq
  exact ⟨log_relation M hr hp heq, pressure_eq M hr hp heq,
    pressure_gt M hr hp heq⟩

/-! ### Planar limit / 平面极限 -/

/-- 【中文】把 `kelvinExponent` 写成常数除以 `r` 的形式。
[English] Rewrite `kelvinExponent` as a constant divided by `r`. -/
theorem kelvinExponent_eq_div (M : KelvinModel) {r : ℝ} (hr : r ≠ 0) :
    kelvinExponent M r =
      (2 * M.gamma * M.Vm / (M.constants.R * M.T)) / r := by
  unfold kelvinExponent
  field_simp

/-- 【中文】**平面极限**：若 `p(r)` 在每个 `r > 0` 处是正值的液滴平衡蒸气
压，则 `r → ∞` 时 `p(r) → p∞`。
[English] **Planar limit**: if `p(r)` is a positive droplet equilibrium vapor
pressure at every `r > 0`, then `p(r) → p∞` as `r → ∞`. -/
theorem kelvin_tendsto : KelvinTendstoStatement := by
  intro M p hp heq
  set c : ℝ := 2 * M.gamma * M.Vm / (M.constants.R * M.T) with hc
  have hpoint : ∀ r : ℝ, 0 < r → p r = M.pInf * Real.exp (c / r) := by
    intro r hr
    rw [pressure_eq M hr (hp r hr) (heq r hr)]
    unfold kelvinPressure
    rw [kelvinExponent_eq_div M (ne_of_gt hr), hc]
  have hlim :
      Tendsto (fun r : ℝ => M.pInf * Real.exp (c / r)) atTop (nhds M.pInf) := by
    have h1 : Tendsto (fun r : ℝ => c / r) atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds (x := c) (f := atTop)).div_atTop tendsto_id
    have h2 : Tendsto (fun r : ℝ => Real.exp (c / r)) atTop (nhds (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp h1
    have h3 := h2.const_mul M.pInf
    simpa using h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (hpoint r hr).symm

/-! ### Signed curvature / 有符号曲率 -/

/-- 【中文】有符号曲率的对数关系：`log(p/p∞) = γVmκ/(RT)`。
[English] Logarithmic relation at signed curvature: `log(p/p∞) = γVmκ/(RT)`. -/
theorem kappa_log (M : KelvinModel) {kappa p : ℝ} (_hp : 0 < p)
    (heq : SignedCurvatureEquilibrium M kappa p) :
    Real.log (p / M.pInf) = kelvinExponentKappa M kappa := by
  have hRT : 0 < M.constants.R * M.T := M.RT_pos
  have hmain :
      M.constants.R * M.T * Real.log (p / M.pInf) = M.Vm * (M.gamma * kappa) := by
    have h := heq
    unfold SignedCurvatureEquilibrium chemicalPotentialVapor chemicalPotentialLiquid at h
    have hsub : M.pInf + M.gamma * kappa - M.pInf = M.gamma * kappa := by ring
    rw [hsub] at h
    linarith
  have hlog :
      Real.log (p / M.pInf) = M.Vm * (M.gamma * kappa) / (M.constants.R * M.T) := by
    rw [eq_div_iff (ne_of_gt hRT)]
    rw [mul_comm (Real.log (p / M.pInf)) (M.constants.R * M.T)]
    exact hmain
  rw [hlog]
  unfold kelvinExponentKappa
  field_simp [ne_of_gt hRT]

/-- 【中文】有符号曲率的对数关系命题。
[English] The signed-curvature logarithmic statement. -/
theorem kelvin_kappa_log : KelvinKappaLogStatement := by
  intro M kappa p hp heq
  exact kappa_log M hp heq

/-- 【中文】有符号曲率的指数形式：`p(κ) = p∞ exp(γVmκ/(RT))`。
[English] Exponential form at signed curvature: `p(κ) = p∞ exp(γVmκ/(RT))`. -/
theorem kappa_pressure (M : KelvinModel) {kappa p : ℝ} (hp : 0 < p)
    (heq : SignedCurvatureEquilibrium M kappa p) :
    p = kelvinPressureKappa M kappa := by
  have hlog := kappa_log M hp heq
  have hexp : Real.exp (kelvinExponentKappa M kappa) = p / M.pInf := by
    rw [← hlog]
    exact Real.exp_log (div_pos hp M.pInf_pos)
  unfold kelvinPressureKappa
  rw [hexp]
  field_simp [ne_of_gt M.pInf_pos]

/-- 【中文】有符号曲率的指数形式命题。
[English] The signed-curvature exponential-form statement. -/
theorem kelvin_kappa_pressure : KelvinKappaPressureStatement := by
  intro M kappa p hp heq
  exact kappa_pressure M hp heq

/-- 【中文】正曲率升压：`0 < κ → p∞ < p(κ)`。
[English] Positive curvature raises the pressure: `0 < κ → p∞ < p(κ)`. -/
theorem kappa_pos (M : KelvinModel) {kappa : ℝ} (hκ : 0 < kappa) :
    M.pInf < kelvinPressureKappa M kappa := by
  have hc : 0 < kelvinExponentKappa M kappa := kelvinExponentKappa_pos M hκ
  have hexp : 1 < Real.exp (kelvinExponentKappa M kappa) :=
    Real.one_lt_exp_iff.mpr hc
  unfold kelvinPressureKappa
  calc M.pInf = M.pInf * 1 := (mul_one M.pInf).symm
    _ < M.pInf * Real.exp (kelvinExponentKappa M kappa) :=
        mul_lt_mul_of_pos_left hexp M.pInf_pos

/-- 【中文】正曲率命题。
[English] The positive-curvature statement. -/
theorem kelvin_kappa_pos : KelvinKappaPosStatement := by
  intro M kappa hκ
  exact kappa_pos M hκ

/-- 【中文】负曲率降压：`κ < 0 → p(κ) < p∞`。
[English] Negative curvature lowers the pressure: `κ < 0 → p(κ) < p∞`. -/
theorem kappa_neg (M : KelvinModel) {kappa : ℝ} (hκ : kappa < 0) :
    kelvinPressureKappa M kappa < M.pInf := by
  have hneg : kelvinExponentKappa M kappa < 0 := kelvinExponentKappa_neg M hκ
  have hexp : Real.exp (kelvinExponentKappa M kappa) < 1 :=
    Real.exp_lt_one_iff.mpr hneg
  unfold kelvinPressureKappa
  calc M.pInf * Real.exp (kelvinExponentKappa M kappa)
      < M.pInf * 1 := mul_lt_mul_of_pos_left hexp M.pInf_pos
    _ = M.pInf := mul_one M.pInf

/-- 【中文】负曲率命题。
[English] The negative-curvature statement. -/
theorem kelvin_kappa_neg : KelvinKappaNegStatement := by
  intro M kappa hκ
  exact kappa_neg M hκ

/-- 【中文】零曲率退化为平面值：`p(0) = p∞`。
[English] Zero curvature reduces to the planar value: `p(0) = p∞`. -/
theorem kappa_zero (M : KelvinModel) : kelvinPressureKappa M 0 = M.pInf := by
  unfold kelvinPressureKappa kelvinExponentKappa
  simp

/-- 【中文】零曲率命题。
[English] The zero-curvature statement. -/
theorem kelvin_kappa_zero : KelvinKappaZeroStatement := by
  intro M
  exact kappa_zero M

/-- 【中文】曲率趋于零的连续性：`κ → 0` 时 `p(κ) → p∞`。
[English] Continuity as the curvature vanishes: `p(κ) → p∞` as `κ → 0`. -/
theorem kappa_tendsto (M : KelvinModel) :
    Tendsto (kelvinPressureKappa M) (nhds 0) (nhds M.pInf) := by
  have harg : Tendsto (fun k : ℝ => kelvinExponentKappa M k) (nhds 0) (nhds 0) := by
    have hg : Tendsto
        (fun k : ℝ => (M.gamma * M.Vm / (M.constants.R * M.T)) * k)
        (nhds 0) (nhds 0) := by
      simpa using
        (tendsto_const_nhds (x := M.gamma * M.Vm / (M.constants.R * M.T))
          (f := nhds (0 : ℝ))).mul tendsto_id
    refine hg.congr' ?_
    filter_upwards with k
    unfold kelvinExponentKappa
    field_simp
  have hexp : Tendsto (fun k : ℝ => Real.exp (kelvinExponentKappa M k))
      (nhds 0) (nhds (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp harg
  have h3 := hexp.const_mul M.pInf
  unfold kelvinPressureKappa
  simpa using h3

/-- 【中文】曲率趋于零的连续性命题。
[English] The curvature-continuity statement. -/
theorem kelvin_kappa_tendsto : KelvinKappaTendstoStatement := by
  intro M
  exact kappa_tendsto M

/-! ### Droplet consistency and strict deviation / 球滴一致性与严格偏离 -/

/-- 【中文】球滴一致性：`κ = 2/r` 时有符号曲率公式与球滴公式一致。
[English] Droplet consistency: at `κ = 2/r` the signed-curvature formula and
the droplet formula agree. -/
theorem droplet_eq_kappa (M : KelvinModel) {r : ℝ} (hr : r ≠ 0) :
    kelvinPressure M r = kelvinPressureKappa M (2 / r) := by
  unfold kelvinPressure kelvinPressureKappa kelvinExponent kelvinExponentKappa
  have harg : 2 * M.gamma * M.Vm / (r * M.constants.R * M.T) =
      M.gamma * M.Vm * (2 / r) / (M.constants.R * M.T) := by
    field_simp
  rw [harg]

/-- 【中文】球滴一致性命题。
[English] The droplet-consistency statement. -/
theorem kelvin_droplet_kappa : KelvinDropletKappaStatement := by
  intro M r hr
  exact droplet_eq_kappa M hr

/-- 【中文】有限半径下蒸气压严格偏离平面值。
[English] At finite radius the vapor pressure deviates strictly from the planar
value. -/
theorem pressure_ne (M : KelvinModel) {r : ℝ} (hr : 0 < r) :
    kelvinPressure M r ≠ M.pInf := by
  have hlt : M.pInf < kelvinPressure M r := by
    have h := kappa_pos M (kappa := 2 / r) (by positivity)
    rwa [← droplet_eq_kappa M (ne_of_gt hr)] at h
  exact ne_of_gt hlt

/-- 【中文】严格偏离命题。
[English] The strict-deviation statement. -/
theorem kelvin_pressure_ne : KelvinPressureNeStatement := by
  intro M r hr
  exact pressure_ne M hr

/-- 【中文】Kelvin 蒸气压恒为正。
[English] The Kelvin vapor pressure is always positive. -/
theorem pressure_pos (M : KelvinModel) (r : ℝ) : 0 < kelvinPressure M r := by
  unfold kelvinPressure
  exact mul_pos M.pInf_pos (Real.exp_pos _)

/-- 【中文】正性命题。
[English] The positivity statement. -/
theorem kelvin_pressure_pos : KelvinPressurePosStatement := by
  intro M r
  exact pressure_pos M r

/-! ### Concrete witnesses / 具体见证 -/

/-- 【中文】见证用的无量纲常量包：`R = 1`（其余常量同样取 1，仅用于见证）。
[English] Dimensionless constants package for the witness: `R = 1` (the other
constants are also set to 1; used only as a witness). -/
def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- 【中文】见证用的无量纲模型：`T = γ = Vm = p∞ = 1`、`μ0 = 0`。
[English] Dimensionless model for the witness: `T = γ = Vm = p∞ = 1`,
`μ0 = 0`. -/
def witnessModel : KelvinModel where
  constants := witnessConstants
  T := 1
  T_pos := by norm_num
  gamma := 1
  gamma_pos := by norm_num
  Vm := 1
  Vm_pos := by norm_num
  pInf := 1
  pInf_pos := by norm_num
  mu0 := 0

/-- 【中文】见证模型在 `r = 1`、`p = e²` 处满足液滴平衡条件。
[English] The witness model satisfies the droplet equilibrium condition at
`r = 1` and `p = e²`. -/
theorem witness_equilibrium : DropletEquilibrium witnessModel 1 (Real.exp 2) := by
  unfold DropletEquilibrium chemicalPotentialVapor chemicalPotentialLiquid
    dropletLiquidPressure laplacePressure witnessModel witnessConstants
  norm_num

/-- 【中文】非空性见证：在见证模型上取 `r = 1`、`p = e²`，平衡条件成立，
`p > p∞` 且 `log(p/p∞) = 2`。
[English] Non-emptiness witness: on the witness model with `r = 1` and
`p = e²`, the equilibrium condition holds, `p > p∞`, and `log(p/p∞) = 2`. -/
theorem kelvin_witness : KelvinWitnessStatement := by
  refine ⟨witnessModel, 1, Real.exp 2, by norm_num, Real.exp_pos 2,
    witness_equilibrium, ?_, ?_⟩
  · simp [witnessModel, Real.one_lt_exp_iff]
  · simp [witnessModel, Real.log_exp]

/-- 【中文】把主定理 `Kelvin.kelvin_equation` 应用到见证实例：得到
`log(e²/p∞) = kelvinExponent witnessModel 1` 与 `p∞ < e²`，后者即
`1 < e²`，故结论非空且指数严格为正（`log` 值为 `2 ≠ 0`）。
[English] Applies the main theorem `Kelvin.kelvin_equation` to the witness
instance: it yields `log(e²/p∞) = kelvinExponent witnessModel 1` and
`p∞ < e²`, i.e. `1 < e²`, so the conclusion is non-vacuous and the exponent is
strictly positive (the `log` value is `2 ≠ 0`). -/
theorem kelvin_witness_instance :
    Real.log (Real.exp 2 / witnessModel.pInf) = kelvinExponent witnessModel 1 ∧
      witnessModel.pInf < Real.exp 2 := by
  have h := kelvin_equation witnessModel (r := 1) (p := Real.exp 2)
    (by norm_num) (Real.exp_pos 2) witness_equilibrium
  exact ⟨h.1, h.2.2⟩

/-- 【中文】凹液面见证：在见证模型上取 `κ = -2`，则 `p(κ) < p∞`。
[English] Concave-surface witness: on the witness model with `κ = -2`, one has
`p(κ) < p∞`. -/
theorem kelvin_concave_witness : KelvinConcaveWitnessStatement := by
  refine ⟨witnessModel, -2, by norm_num, ?_⟩
  simpa [witnessModel] using kappa_neg witnessModel (kappa := -2) (by norm_num)

end

end Kelvin
