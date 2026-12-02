/-
  Theory TH-000108 — Legendre Transformation of Thermodynamic Potentials
  (热力学势的 Legendre 变换)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh):
  由 $dU=TdS-pdV+\sum_i\mu_i dn_i$ 出发,定义 $F=U-TS$、$H=U+pV$ 与
  $G=U-TS+pV$。则
  $dF=-SdT-pdV+\sum_i\mu_i dn_i$、
  $dH=TdS+Vdp+\sum_i\mu_i dn_i$、
  $dG=-SdT+Vdp+\sum_i\mu_i dn_i$。
  因此 $S=-(\partial F/\partial T)_{V,n}=-(\partial G/\partial T)_{p,n}$、
  $V=(\partial G/\partial p)_{T,n}$,其余自然变量导数也相应成立。
  这些微分恒等式是定义的代数推论;Legendre 变换的整体可逆性还要求适当的
  凸性或凹性定义域。

  Theory Card (statement_en):
  Starting from $dU=TdS-pdV+\sum_i\mu_i dn_i$, define $F=U-TS$, $H=U+pV$,
  and $G=U-TS+pV$.  Their differentials are
  $dF=-SdT-pdV+\sum_i\mu_i dn_i$,
  $dH=TdS+Vdp+\sum_i\mu_i dn_i$, and
  $dG=-SdT+Vdp+\sum_i\mu_i dn_i$.
  Thus $S=-(\partial F/\partial T)_{V,n}=-(\partial G/\partial T)_{p,n}$,
  $V=(\partial G/\partial p)_{T,n}$, and analogous natural-variable
  derivatives follow.  The differential identities are algebraic
  consequences of the definitions; global invertibility of a Legendre
  transform additionally requires the appropriate convexity or concavity
  domain.

  Module layout / 模块布局:
  * `Definitions` — the differentiable process `Process m` in the energy
    representation (entropy `S`, volume `V`, amounts `n`, internal energy
    `U`, temperature `T`, pressure `p`, chemical potentials `μ`) with the
    first law as the explicit field `first_law`; the Legendre potentials
    `Process.F`, `Process.H`, `Process.G`; the algebraic relations
    `F = H - TS - pV`, `H = F + TS + pV`, `G = F + pV`, `G = H - TS`;
    the kernel bridge `Process.toThermoState` and
    `Process.toThermoState_potentials`; and the one-dimensional conjugate
    interfaces `HelmholtzConjugate` and `EnthalpyConjugate` with the local
    invertibility condition `U'(x y) = y` (respectively `U'(x p) = -p`).
  * `Proofs.Basic` — the three differential identities
    `Process.hasDerivAt_F`, `Process.hasDerivAt_H`, `Process.hasDerivAt_G`,
    their fixed-variable corollaries, and the one-dimensional envelope
    theorems `HelmholtzConjugate.hasDerivAt_transform`,
    `EnthalpyConjugate.hasDerivAt_transform`.
  * `Statements` — card-facing forms `helmholtz_differential`,
    `enthalpy_differential`, `gibbs_differential`, the conjunction
    `three_differentials`, the kernel bridge instantiation, a concrete
    non-vacuous one-component process `exampleProcess` with numeric checks,
    and `helmholtz_identity_fails_without_first_law`, which shows that the
    first law is essential.

  Formalization notes / 形式化说明:
  * The first law is not assumed as a theorem; it is an explicit
    differentiable-process hypothesis.  The card's differential identities
    are then derived by the product rule and ring algebra, without adding
    any physical bridge premise.
  * The natural-variable derivative statements
    $(\partial F/\partial T)_{V,n}=-S$ and
    $(\partial G/\partial p)_{T,n}=V$ are proved as directional derivative
    statements along processes on which the other variables are held fixed
    (their derivatives vanish).  This is the differential content of the
    partial-derivative notation.
  * Global invertibility of a Legendre transform is *not* assumed.  The
    one-dimensional envelope theorems take the local conjugacy condition
    `U'(x y) = y` (or `U'(x p) = -p`) as an explicit hypothesis, exactly
    where the card says a convexity/concavity domain is needed for global
    invertibility.
  * The kernel's `ThermoState` requires positive `T`, `p`, `V`; the bridge
    `Process.toThermoState` takes these as explicit arguments.  The
    differential identities themselves do not require positivity.

  Toolchain: leanprover/lean4:v4.36.0, mathlib v4.36.0, kernel-1.0.0.
-/
import Statements

namespace Legendre

end Legendre
