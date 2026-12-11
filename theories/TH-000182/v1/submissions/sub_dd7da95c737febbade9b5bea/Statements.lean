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
import Definitions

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
