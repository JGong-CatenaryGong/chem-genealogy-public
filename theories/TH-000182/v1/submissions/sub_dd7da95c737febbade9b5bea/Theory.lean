/-
  ChemLean formalization task — entry module.

  Theory: TH-000182 v1 — Kelvin Curvature Equation for Equilibrium Vapor Pressure
          平衡蒸气压的 Kelvin 曲率方程.

  【中文】本工件把 Kelvin 方程形式化为宏观毛细模型下的条件定理链：

  * `Kelvin.KelvinModel` 打包温度 `T > 0`、表面张力 `γ > 0`、液体摩尔体积
    `Vm > 0`、平面饱和蒸气压 `p∞ > 0` 与平面参考化学势 `μ0`；
  * `Kelvin.chemicalPotentialLiquid` 实现不可压缩液体的线性化学势
    `μ_l(P) = μ0 + Vm (P − p∞)`，`Kelvin.chemicalPotentialVapor` 实现理想
    蒸气的对数化学势 `μ_v(p) = μ0 + RT log(p/p∞)`；
  * `Kelvin.laplacePressure` 给出 Laplace 压力 `2γ/r`，
    `Kelvin.DropletEquilibrium` 是液滴的等温化学势相等条件；
  * 主定理 `Kelvin.kelvin_equation`：对 `r > 0`、`p > 0` 的平衡液滴，
    $$\log\frac{p}{p_\infty}=\frac{2\gamma V_m}{rRT},\qquad
      p=p_\infty e^{2\gamma V_m/(rRT)},\qquad p>p_\infty;$$
  * `Kelvin.kelvin_tendsto`：`r → ∞` 时 `p → p∞`；
  * `Kelvin.kelvin_kappa_log` / `kelvin_kappa_pressure`：以有符号曲率 `κ`
    表述的一般形式 `log(p(κ)/p∞) = γVmκ/(RT)`，
    `p(κ) = p∞ exp(γVmκ/(RT))`；
  * `Kelvin.kelvin_kappa_pos` / `kelvin_kappa_neg`：凸液面 `κ > 0` 升压、
    凹液面 `κ < 0` 降压，符号相反；
  * `Kelvin.kelvin_droplet_kappa`：球滴取 `κ = 2/r` 时两式一致；
  * `Kelvin.kelvin_witness` / `kelvin_concave_witness`：具体见证，说明结论
    非空且符号确实反转。

  【English】This artifact formalizes the Kelvin equation as a conditional
  theorem chain in the macroscopic capillarity model:

  * `Kelvin.KelvinModel` bundles the temperature `T > 0`, surface tension
    `γ > 0`, liquid molar volume `Vm > 0`, planar saturation pressure
    `p∞ > 0`, and the planar reference chemical potential `μ0`;
  * `Kelvin.chemicalPotentialLiquid` implements the linear chemical potential
    of the incompressible liquid, `μ_l(P) = μ0 + Vm (P − p∞)`, while
    `Kelvin.chemicalPotentialVapor` implements the logarithmic chemical
    potential of the ideal vapor, `μ_v(p) = μ0 + RT log(p/p∞)`;
  * `Kelvin.laplacePressure` is the Laplace pressure `2γ/r`, and
    `Kelvin.DropletEquilibrium` is the isothermal chemical-potential equality
    for a droplet;
  * main theorem `Kelvin.kelvin_equation`: for an equilibrium droplet with
    `r > 0` and `p > 0`,
    $$\log\frac{p}{p_\infty}=\frac{2\gamma V_m}{rRT},\qquad
      p=p_\infty e^{2\gamma V_m/(rRT)},\qquad p>p_\infty;$$
  * `Kelvin.kelvin_tendsto`: `p → p∞` as `r → ∞`;
  * `Kelvin.kelvin_kappa_log` / `kelvin_kappa_pressure`: the general form in
    signed curvature `κ`, `log(p(κ)/p∞) = γVmκ/(RT)` and
    `p(κ) = p∞ exp(γVmκ/(RT))`;
  * `Kelvin.kelvin_kappa_pos` / `kelvin_kappa_neg`: a convex surface
    (`κ > 0`) raises the vapor pressure and a concave one (`κ < 0`) lowers it,
    with opposite signs;
  * `Kelvin.kelvin_droplet_kappa`: the two formulas agree at `κ = 2/r`;
  * `Kelvin.kelvin_witness` / `kelvin_concave_witness`: concrete witnesses
    showing the conclusions are non-vacuous and the sign genuinely reverses.

  Primary declaration: `Kelvin.kelvin_equation` (proved in `Proofs.lean`).
-/
import Definitions
import Statements
import Proofs
