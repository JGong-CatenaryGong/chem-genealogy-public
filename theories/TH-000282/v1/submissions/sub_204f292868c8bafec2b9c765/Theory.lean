import Definitions
import Statements
import Proofs

/-!
# Gouy–Chapman nonlinear surface-charge–potential relation (TH-000282, GOUYCHAP)

This artifact formalizes the nonlinear Gouy–Chapman (Gouy–Chapman / Grahame)
surface-charge–potential relation for a symmetric `z:z` electrolyte in the semi-infinite
planar point-ion continuum model at `x > 0` adjoining a planar interface at `x = 0`.

## Model and equations (card statement)

* `GOUYCHAP.poissonBoltzmannRHS`: the nonlinear Poisson–Boltzmann right-hand side
  `(2 z e n_b / ε) sinh(z e ψ(x) / (k_B T))`.  Equivalently, Poisson's law `-ε ψ'' = ρ`
  with equilibrium Boltzmann number densities `n_±(x) = n_b exp(∓ z e ψ(x)/(k_B T))`
  (`boltzmannCationDensity`, `boltzmannAnionDensity`) gives space charge density
  `ρ(x) = z e (n_+ - n_-) = -2 z e n_b sinh(...)` (`spaceChargeDensity_eq`,
  `poisson_eq_iff_pb_eq`).
* `GOUYCHAP.surfaceChargeDensity`: surface charge density `σ_s = -ε ψ'(0)` in the card's
  sign convention (`GOUYCHAP.siUnitsConvention` records SI units `V`, `C m^-2` and the
  bulk reference `ψ(∞) = 0` via `ChemLean.Kernel.QuantityConvention`).
* `GOUYCHAP.grahameRHS`: `√(8 ε n_b k_B T) sinh(z e ψ₀ / (2 k_B T))`.
* `GOUYCHAP.GouyChapmanModel`: bundled model carrying explicit positivity, regularity,
  Poisson–Boltzmann, boundary, and far-field fields; `e` and `k_B` are taken from the
  shared kernel `ChemLean.Kernel.PhysicalConstants` (whose fields `eCharge_pos` and
  `kB_pos` supply positivity).  Unpacking theorems `GouyChapmanModel.first_integral` and
  `GouyChapmanModel.surface_charge` recover the explicit-hypothesis main results.

## Main results (substantive proofs, not definition unfolding)

1. First integral (`GOUYCHAP.first_integral_of_pb`, `GouyChapmanModel.first_integral`):
   from the PB equation on `x > 0`, far-field `ψ, ψ' → 0`, and positivity `ε, T, k_B > 0`,
   for every `x ≥ 0`
   `(ψ'(x))^2 = (8 n_b k_B T / ε) sinh^2(z e ψ(x)/(2 k_B T))`.
   The proof differentiates the energy `E(x) = (ψ'(x))^2 - (4 n_b k_B T/ε) cosh(zeψ/(k_B T))`,
   shows `E` is constant on `(0, ∞)` by `IsOpen.is_const_of_deriv_eq_zero`, identifies the
   constant by taking `x → ∞` (`tendsto_nhds_unique`), and extends to `x = 0` by
   right-continuity.  Finally `cosh(2u) - 1 = 2 sinh^2(u)` (`Real.cosh_two_mul`, `Real.cosh_sq`)
   gives the exact `sinh^2` form.
2. Surface derivative sign (`GOUYCHAP.deriv_neg_of_surface_pos`,
   `GOUYCHAP.deriv_pos_of_surface_neg`): for positive `z, e, n_b, ε, T, k_B`,
   `ψ(0) > 0` implies `ψ'(0) < 0` and `ψ(0) < 0` implies `ψ'(0) > 0`.  This is the step
   that selects the signed Grahame root rather than merely a `±` branch of the squared
   first integral; it follows from the first-exit infimum of `{x ≥ 0 : ψ(x) ≤ 0}` (or
   `{x ≥ 0 : ψ(x) ≥ 0}`), monotonicity of `ψ'` from the sign of `ψ''`, and Lagrange's MVT.
3. Nonlinear surface-charge–potential relation (`GOUYCHAP.surface_charge_eq_grahame`,
   primary declaration; `GouyChapmanModel.surface_charge`):
   with `σ_s = -ε ψ'(0)` and `ψ(0) = ψ₀`,
   `σ_s = √(8 ε n_b k_B T) sinh(z e ψ₀ / (2 k_B T))`
   for positive `z, e, n_b, ε, T, k_B`.  Squaring `σ_s` and `grahameRHS` gives equal squares
   from the first integral at `x = 0` (using `Real.sq_sqrt` with `8 ε n_b k_B T ≥ 0`), and the
   sign law of `ψ'(0)` relative to `ψ₀` selects the signed equality.

## Relation-relevant corollaries and non-vacuity

Auxiliary results prove `(σ_s)^2 = 8 ε n_b k_B T sinh^2(z e ψ₀/(2 k_B T))`, the vanishing
and sign characterizations `σ_s = 0 ↔ ψ₀ = 0`, `0 < σ_s ↔ 0 < ψ₀`, `σ_s < 0 ↔ ψ₀ < 0`,
strict monotonicity of the Grahame function in `ψ₀`, and its odd symmetry in `ψ₀`.

The concrete model `GOUYCHAP.witnessModel` (`Proofs/Witness.lean`) supplies an exact
analytic profile `witnessPsi(x) = 2(ln(1 + w) - ln(1 - w))` with `w = (1/2)e^{-x}` for
`z = 1`, `e = 1`, `n_b = 1/2`, `ε = 1`, `T = 1`, `k_B = 1`, satisfying all hypotheses of the
main theorems.  It has nonzero surface potential `2 ln 3 > 0`, surface slope `-8/3`,
and surface charge `σ_s = 8/3`, independently matched by the Grahame right-hand side
`√4 · sinh(ln 3) = 8/3` (`witness_main_theorem_nontrivial`, `witness_model_surface_charge`).

## Scope and non-claims

The artifact proves only the stated model relations under the explicit equilibrium,
planar geometry, constant permittivity, ideal Boltzmann point-ion, symmetric `z:z`
semi-infinite electrolyte hypotheses.  It does not formalize or assert finite ion size,
specific adsorption, Stern-layer structure, activity corrections, solvent ordering,
curvature, or an unrestricted empirical charge law.

中文摘要：本工件在点电荷连续介质、半无限对称 `z:z` 电解质平面界面模型中形式化 Gouy–Chapman
（Grahame）非线性表面电荷–电位关系。模型结合平衡 Boltzmann 离子分布给出的空间电荷与
Poisson 静电学，得到非线性 PB 方程 `ψ'' = (2 z e n_b/ε) sinh(z e ψ/(k_B T))`（`x > 0`），
并采用远场条件 `ψ(∞)=0`、`ψ'(∞)=0`、表面边界条件 `ψ(0)=ψ₀` 与符号约定 `σ_s = -ε ψ'(0)`。
主定理 `GOUYCHAP.surface_charge_eq_grahame` 在显式正参数与可微性假设下证明
`σ_s = √(8 ε n_b k_B T) sinh(z e ψ₀/(2 k_B T))`；为此先证明首积分
`(ψ'(x))^2 = (8 n_b k_B T/ε) sinh²(z e ψ(x)/(2 k_B T))`（`x ≥ 0`），再证明表面梯度符号定律
以排除平方根分支歧义。另提供 `GouyChapmanModel` 打包模型及其解包定理（元电荷与 Boltzmann
常数复用 kernel `PhysicalConstants`）、平方形式、零点与符号等价、单调性、奇对称性等
关系分析结果，以及满足全部前提的精确解析见证 `witnessModel`（`ψ₀ = 2 ln 3 > 0`，
`ψ'(0) = -8/3`，`σ_s = 8/3`），保证非空虚且非纯定义展开。本工件不主张有限离子尺寸、
特异吸附、Stern 层结构、活度修正、溶剂有序化或曲率等被排除的效应。
-/
