/-
  Source-annotated interface copy — Theory TH-000108 v3
  (Legendre Transformation of Thermodynamic Potentials / 热力学势的 Legendre 变换).
  theory_no: TH-000108
  version: 3
  submission_id: sub_d5eebc4cdfe658eabdab5f46
  repo_path: theories/TH-000108/v3/submissions/sub_d5eebc4cdfe658eabdab5f46
  repo_commit: 5f2d9fc4982a0d3d2b79ff4229bbb5c9165ad783

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Basic.lean` and `Statements.lean` (declaration
  names, signatures, definition bodies and proof texts preserved).  Only the
  module-level `import` lines were lifted to the top of this file and the
  artifact-local imports (`Definitions`, `Proofs`, `Proofs.Basic`) were
  dropped because the source modules form one interface module here.  No
  declaration is altered.
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-
  Theory TH-000108 — Legendre Transformation of Thermodynamic Potentials
  (热力学势的 Legendre 变换)

  Definitions module / 定义模块.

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

  Formalization design / 形式化设计:
  * A thermodynamic process is modelled as a differentiable one-parameter
    family of states in the energy representation: entropy `S t`, volume
    `V t`, amounts `n i t`, internal energy `U t`, temperature `T t`,
    pressure `p t`, and chemical potentials `μ i t`.  The first law is the
    explicit hypothesis `first_law`, pulled back to the process parameter:
    `U'(t) = T(t) S'(t) - p(t) V'(t) + ∑ i, μ i(t) n i'(t)`.
  * The Legendre-transformed potentials `F`, `H`, `G` are defined exactly as
    in the card: `F = U - T S`, `H = U + p V`, `G = U - T S + p V`.
  * The kernel structure `ChemLean.Kernel.Thermo.ThermoState` and
    `ThermodynamicPotentials` are reused for the pointwise equilibrium
    state; the bridge `toThermoState` shows that the process potentials at
    any positive-temperature/positive-pressure/positive-volume point are a
    kernel thermodynamic state satisfying the kernel potential identities.

  No additional physical premise is hidden in the definitions: the first law
  is a named, explicit hypothesis of `Process`, and every theorem that uses
  positivity states it as an explicit argument.

  Toolchain: leanprover/lean4:v4.36.0, mathlib v4.36.0, kernel-1.0.0.
-/

namespace Legendre

open ChemLean.Kernel
open scoped BigOperators

/-- A differentiable thermodynamic process in the energy representation.

The state at process parameter `t : ℝ` is described by entropy `S t`, volume
`V t` and component amounts `n i t`.  The conjugate intensive quantities are
the temperature `T t`, the pressure `p t` and the chemical potentials
`μ i t`.  The fields `T'`, `p'`, `S'`, `V'` and `n'` are the derivatives of
the corresponding state functions with respect to `t`, and `hasDeriv_*`
records that these derivatives are the actual derivatives.

The field `first_law` is the Theory Card's starting point
$dU=TdS-pdV+\sum_i\mu_i\,dn_i$, pulled back to the process:
$U'(t)=T(t)S'(t)-p(t)V'(t)+\sum_i\mu_i(t)n_i'(t)$.
It is an explicit hypothesis, not a theorem derived from the definitions.

The number of chemical components is `m`; `Fin m` is finite, so all
component sums are finite sums. -/
structure Process (m : ℕ) where
  /-- Temperature $T(t)$ along the process. -/
  T : ℝ → ℝ
  /-- Derivative $T'(t)$ of the temperature. -/
  T' : ℝ → ℝ
  /-- Pressure $p(t)$ along the process. -/
  p : ℝ → ℝ
  /-- Derivative $p'(t)$ of the pressure. -/
  p' : ℝ → ℝ
  /-- Entropy $S(t)$ along the process. -/
  S : ℝ → ℝ
  /-- Derivative $S'(t)$ of the entropy. -/
  S' : ℝ → ℝ
  /-- Volume $V(t)$ along the process. -/
  V : ℝ → ℝ
  /-- Derivative $V'(t)$ of the volume. -/
  V' : ℝ → ℝ
  /-- Internal energy $U(t)$ along the process. -/
  U : ℝ → ℝ
  /-- Amount $n_i(t)$ of component `i`. -/
  n : Fin m → ℝ → ℝ
  /-- Derivative $n_i'(t)$ of the amount of component `i`. -/
  n' : Fin m → ℝ → ℝ
  /-- Chemical potential $\mu_i(t)$ of component `i`. -/
  μ : Fin m → ℝ → ℝ
  /-- The function `T'` is the derivative of `T`. -/
  hasDeriv_T : ∀ t, HasDerivAt T (T' t) t
  /-- The function `p'` is the derivative of `p`. -/
  hasDeriv_p : ∀ t, HasDerivAt p (p' t) t
  /-- The function `S'` is the derivative of `S`. -/
  hasDeriv_S : ∀ t, HasDerivAt S (S' t) t
  /-- The function `V'` is the derivative of `V`. -/
  hasDeriv_V : ∀ t, HasDerivAt V (V' t) t
  /-- The function `n' i` is the derivative of `n i` for every component. -/
  hasDeriv_n : ∀ i t, HasDerivAt (n i) (n' i t) t
  /-- The first law along the process:
  $U'(t)=T(t)S'(t)-p(t)V'(t)+\sum_i\mu_i(t)n_i'(t)$. -/
  first_law : ∀ t,
    HasDerivAt U (T t * S' t - p t * V' t + ∑ i, μ i t * n' i t) t

namespace Process

variable {m : ℕ} (M : Process m)

/-- Helmholtz free energy along the process, $F=U-TS$. -/
def F (t : ℝ) : ℝ := M.U t - M.T t * M.S t

/-- Enthalpy along the process, $H=U+pV$. -/
def H (t : ℝ) : ℝ := M.U t + M.p t * M.V t

/-- Gibbs free energy along the process, $G=U-TS+pV$. -/
def G (t : ℝ) : ℝ := M.U t - M.T t * M.S t + M.p t * M.V t

@[simp]
theorem F_def (t : ℝ) : M.F t = M.U t - M.T t * M.S t := rfl

@[simp]
theorem H_def (t : ℝ) : M.H t = M.U t + M.p t * M.V t := rfl

@[simp]
theorem G_def (t : ℝ) : M.G t = M.U t - M.T t * M.S t + M.p t * M.V t := rfl

/-- Algebraic relation $F = H - TS - pV$, an immediate consequence of the
definitions. -/
theorem F_eq_H_sub_TS_sub_pV (t : ℝ) :
    M.F t = M.H t - M.T t * M.S t - M.p t * M.V t := by
  rw [F_def, H_def]
  ring

/-- Algebraic relation $H = F + TS + pV$, an immediate consequence of the
definitions. -/
theorem H_eq_F_add_TS_add_pV (t : ℝ) :
    M.H t = M.F t + M.T t * M.S t + M.p t * M.V t := by
  rw [F_def, H_def]
  ring

/-- Algebraic relation $G = F + pV$; this is the Legendre step that replaces
the volume `V` by the pressure `p` as control variable. -/
theorem G_eq_F_add_pV (t : ℝ) : M.G t = M.F t + M.p t * M.V t := by
  rw [G_def, F_def]

/-- Algebraic relation $G = H - TS$; this is the Legendre step that replaces
the entropy `S` by the temperature `T` as control variable. -/
theorem G_eq_H_sub_TS (t : ℝ) : M.G t = M.H t - M.T t * M.S t := by
  rw [G_def, H_def]
  ring

/-- The pointwise equilibrium state associated with a process at a parameter
`t`, in the kernel's `ThermoState` representation.

The kernel structure requires positive temperature, pressure and volume;
these are explicit hypotheses, used only in this bridge and not in the
differential identities.  The fields `H`, `G`, `A` are the process
potentials `M.H`, `M.G`, `M.F`. -/
def toThermoState (t : ℝ) (hT : 0 < M.T t) (hp : 0 < M.p t)
    (hV : 0 < M.V t) : ThermoState where
  T := M.T t
  P := M.p t
  V := M.V t
  U := M.U t
  H := M.H t
  S := M.S t
  G := M.G t
  A := M.F t
  T_pos := hT
  P_pos := hp
  V_pos := hV

/-- The process potentials satisfy the kernel's explicit Legendre potential
relations `H = U + pV`, `G = H - TS` and `A = U - TS` (`A` is the kernel's
name for the Helmholtz energy `F`). -/
theorem toThermoState_potentials (t : ℝ) (hT : 0 < M.T t) (hp : 0 < M.p t)
    (hV : 0 < M.V t) :
    ThermodynamicPotentials (M.toThermoState t hT hp hV) where
  enthalpy_def := by
    simp only [toThermoState, H_def]
  gibbs_def := by
    simp only [toThermoState, G_def, H_def]
    ring
  helmholtz_def := by
    simp only [toThermoState, F_def]

/-- Kernel bridge: at a positive-temperature, positive-pressure,
positive-volume point of the process, the Gibbs energy computed from the
process potentials equals the Helmholtz energy plus `pV`.  This is the kernel
theorem `ThermodynamicPotentials.gibbs_eq_helmholtz_add_PV` instantiated at
the process state, and it is the interface used by relation analysis. -/
theorem toThermoState_gibbs_eq_helmholtz_add_pV (t : ℝ) (hT : 0 < M.T t)
    (hp : 0 < M.p t) (hV : 0 < M.V t) :
    (M.toThermoState t hT hp hV).G = (M.toThermoState t hT hp hV).A + M.p t * M.V t :=
  ThermodynamicPotentials.gibbs_eq_helmholtz_add_PV
    (M.toThermoState_potentials t hT hp hV)

/-- The bridge is consistent with the process definition of `G`:
the kernel Gibbs energy is `M.G t`. -/
theorem toThermoState_G (t : ℝ) (hT : 0 < M.T t) (hp : 0 < M.p t)
    (hV : 0 < M.V t) :
    (M.toThermoState t hT hp hV).G = M.G t := rfl

/-- The bridge is consistent with the process definition of the Helmholtz
energy: the kernel field `A` is `M.F t`. -/
theorem toThermoState_A (t : ℝ) (hT : 0 < M.T t) (hp : 0 < M.p t)
    (hV : 0 < M.V t) :
    (M.toThermoState t hT hp hV).A = M.F t := rfl

end Process

/-- A one-dimensional Legendre conjugate pair: a potential `U` on a control
coordinate `x`, with `x y` the coordinate at which the conjugate variable
takes the value `y`.  The relation `U'(x y) = y` is exactly the local
invertibility (conjugacy) condition: it says that `x y` is a critical point
of `x ↦ U x - y * x`, i.e. the Legendre transform is stationary there.

This structure is used only for the one-dimensional envelope theorems; it
does not assume global convexity, matching the Theory Card's remark that
global invertibility needs a convexity or concavity domain. -/
structure Conjugate1D where
  /-- The potential, for example internal energy as a function of entropy. -/
  U : ℝ → ℝ
  /-- The conjugate control map, for example entropy as a function of
  temperature. -/
  x : ℝ → ℝ
  /-- Derivative of the control map. -/
  x' : ℝ → ℝ
  /-- The control map is differentiable with derivative `x'`. -/
  hasDeriv_x : ∀ y, HasDerivAt x (x' y) y
  /-- Conjugacy/invertibility condition `U'(x y) = y`. -/
  conjugate : ∀ y, HasDerivAt U y (x y)

namespace Conjugate1D

variable (C : Conjugate1D)

/-- The Helmholtz-type Legendre transform $F(y)=U(x(y))-y\,x(y)$ of a
one-dimensional potential. -/
def helmholtz (y : ℝ) : ℝ := C.U (C.x y) - y * C.x y

/-- The enthalpy-type Legendre transform $H(y)=U(x(y))+y\,x(y)$, used when
the conjugate variable has the opposite sign (for example `p = -∂U/∂V`). -/
def enthalpy (y : ℝ) : ℝ := C.U (C.x y) + y * C.x y

end Conjugate1D

end Legendre

/-
  Theory TH-000108 — Legendre Transformation of Thermodynamic Potentials
  (热力学势的 Legendre 变换)

  Proofs/Basic module: the differential identities for the Legendre
  potentials along a thermodynamic process, their fixed-variable
  corollaries, and the one-dimensional Legendre envelope theorems.

  All results are proved from the definitions and the explicit first law in
  `Process`; no further physical premise is introduced.  The only
  assumptions used are the differentiability fields of `Process`, the first
  law, and (for the corollaries) explicit vanishing of the derivatives of
  the variables held fixed.

  Toolchain: leanprover/lean4:v4.36.0, mathlib v4.36.0, kernel-1.0.0.
-/

namespace Legendre

open scoped BigOperators

namespace Process

variable {m : ℕ} (M : Process m)

/-- Derivative of the potential energy `U` along the process, restated in
the exact shape of the first law.  This is the explicit hypothesis
`Process.first_law`, unfolded for later algebraic recombination. -/
theorem hasDerivAt_U (t : ℝ) :
    HasDerivAt M.U (M.T t * M.S' t - M.p t * M.V' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t :=
  M.first_law t

/-- Derivative of the enthalpy-type product `T S`. -/
theorem hasDerivAt_T_mul_S (t : ℝ) :
    HasDerivAt (fun s => M.T s * M.S s)
      (M.T' t * M.S t + M.T t * M.S' t) t :=
  (M.hasDeriv_T t).mul (M.hasDeriv_S t)

/-- Derivative of the Gibbs-type product `p V`. -/
theorem hasDerivAt_p_mul_V (t : ℝ) :
    HasDerivAt (fun s => M.p s * M.V s)
      (M.p' t * M.V t + M.p t * M.V' t) t :=
  (M.hasDeriv_p t).mul (M.hasDeriv_V t)

/-! ### Differential identities for `F`, `H`, `G` -/

/-- **Helmholtz differential identity.**  Along a process satisfying the
first law,
$$dF=-S\,dT-p\,dV+\sum_i\mu_i\,dn_i,$$
i.e. in process-parameter form
$$F'(t)=-S(t)T'(t)-p(t)V'(t)+\sum_i\mu_i(t)n_i'(t).$$
This is the Theory Card's first displayed differential, proved as an
algebraic consequence of `F = U - TS` and the first law. -/
theorem hasDerivAt_F (t : ℝ) :
    HasDerivAt M.F (-(M.S t) * M.T' t - M.p t * M.V' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t := by
  have h := (M.hasDerivAt_U t).sub (M.hasDerivAt_T_mul_S t)
  convert h using 1
  · ext s
    simp [F]
  · ring

/-- **Enthalpy differential identity.**  Along a process satisfying the
first law,
$$dH=T\,dS+V\,dp+\sum_i\mu_i\,dn_i,$$
i.e. in process-parameter form
$$H'(t)=T(t)S'(t)+V(t)p'(t)+\sum_i\mu_i(t)n_i'(t).$$
This is the Theory Card's second displayed differential, proved from
`H = U + pV` and the first law. -/
theorem hasDerivAt_H (t : ℝ) :
    HasDerivAt M.H (M.T t * M.S' t + M.V t * M.p' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t := by
  have h := (M.hasDerivAt_U t).add (M.hasDerivAt_p_mul_V t)
  convert h using 1
  · ext s
    simp [H]
  · ring

/-- **Gibbs differential identity.**  Along a process satisfying the first
law,
$$dG=-S\,dT+V\,dp+\sum_i\mu_i\,dn_i,$$
i.e. in process-parameter form
$$G'(t)=-S(t)T'(t)+V(t)p'(t)+\sum_i\mu_i(t)n_i'(t).$$
This is the Theory Card's third displayed differential, proved from
`G = U - TS + pV` and the first law. -/
theorem hasDerivAt_G (t : ℝ) :
    HasDerivAt M.G (-(M.S t) * M.T' t + M.V t * M.p' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t := by
  have h := ((M.hasDerivAt_U t).sub (M.hasDerivAt_T_mul_S t)).add
    (M.hasDerivAt_p_mul_V t)
  convert h using 1
  · ext s
    simp [G]
  · ring

/-! ### Natural-variable derivatives at fixed variables -/

/-- **$(\partial F/\partial T)_{V,n}=-S$.**  Along a process on which the
volume and all component amounts are held fixed, the Helmholtz differential
reduces to $dF=-S\,dT$, hence the derivative of `F` with respect to the
process parameter is `-S T'`. -/
theorem hasDerivAt_F_fixed_volume (t : ℝ) (hV : M.V' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.F (-(M.S t) * M.T' t) t := by
  have h := M.hasDerivAt_F t
  convert h using 1; simp [hV, hn]

/-- **$(\partial F/\partial V)_{T,n}=-p$.**  Along a process at fixed
temperature and fixed amounts, the Helmholtz differential reduces to
$dF=-p\,dV$. -/
theorem hasDerivAt_F_fixed_temperature (t : ℝ) (hT : M.T' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.F (-(M.p t) * M.V' t) t := by
  have h := M.hasDerivAt_F t
  convert h using 1; simp [hT, hn]

/-- **$(\partial H/\partial S)_{p,n}=T$.**  Along a process at fixed
pressure and fixed amounts, the enthalpy differential reduces to
$dH=T\,dS$. -/
theorem hasDerivAt_H_fixed_pressure (t : ℝ) (hp : M.p' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.H (M.T t * M.S' t) t := by
  have h := M.hasDerivAt_H t
  convert h using 1; simp [hp, hn]

/-- **$(\partial H/\partial p)_{S,n}=V$.**  Along a process at fixed
entropy and fixed amounts, the enthalpy differential reduces to
$dH=V\,dp$. -/
theorem hasDerivAt_H_fixed_entropy (t : ℝ) (hS : M.S' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.H (M.V t * M.p' t) t := by
  have h := M.hasDerivAt_H t
  convert h using 1; simp [hS, hn]

/-- **$(\partial G/\partial T)_{p,n}=-S$.**  Along a process at fixed
pressure and fixed amounts, the Gibbs differential reduces to
$dG=-S\,dT$. -/
theorem hasDerivAt_G_fixed_pressure_temperature (t : ℝ) (hp : M.p' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.G (-(M.S t) * M.T' t) t := by
  have h := M.hasDerivAt_G t
  convert h using 1; simp [hp, hn]

/-- **$(\partial G/\partial p)_{T,n}=V$.**  Along a process at fixed
temperature and fixed amounts, the Gibbs differential reduces to
$dG=V\,dp$. -/
theorem hasDerivAt_G_fixed_temperature (t : ℝ) (hT : M.T' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.G (M.V t * M.p' t) t := by
  have h := M.hasDerivAt_G t
  convert h using 1; simp [hT, hn]

end Process

/-! ### One-dimensional Legendre envelope theorems -/

/-- A one-dimensional Helmholtz conjugate pair: `U` is a potential on a
control coordinate, `S T` is the coordinate at which the conjugate variable
equals `T`, and `U'(S T) = T`.

This is the local conjugacy (stationarity) condition for the Legendre
transform `F(T) = U(S T) - T S T`.  The structure does not assume global
convexity or a globally defined inverse map; that extra requirement is
exactly what the Theory Card flags for global invertibility. -/
structure HelmholtzConjugate where
  /-- The potential, for example internal energy as a function of entropy. -/
  U : ℝ → ℝ
  /-- The conjugate control map, for example entropy as a function of
  temperature. -/
  S : ℝ → ℝ
  /-- Derivative of the control map. -/
  S' : ℝ → ℝ
  /-- The control map is differentiable with derivative `S'`. -/
  hasDeriv_S : ∀ T, HasDerivAt S (S' T) T
  /-- Conjugacy/stationarity condition `U'(S T) = T`. -/
  conjugate : ∀ T, HasDerivAt U T (S T)

namespace HelmholtzConjugate

variable (C : HelmholtzConjugate)

/-- The Helmholtz-type Legendre transform $F(T)=U(S(T))-T\,S(T)$. -/
def transform (T : ℝ) : ℝ := C.U (C.S T) - T * C.S T

/-- **Helmholtz envelope theorem.**  If `S T` is a conjugate coordinate with
`U'(S T) = T`, then the Legendre transform
$F(T)=U(S(T))-T\,S(T)$ has derivative $F'(T)=-S(T)$, i.e.
$(\partial F/\partial T)=-S$.  This is the one-dimensional core of the
natural-variable identity $S=-(\partial F/\partial T)_{V,n}$: the conjugate
coordinate is recovered as minus the derivative of the transform.

The hypothesis `U'(S T) = T` is exactly the local invertibility/conjugacy
condition.  Global invertibility (and hence a globally defined transform)
would additionally require a convexity or concavity domain; no such global
claim is made here. -/
theorem hasDerivAt_transform (T : ℝ) :
    HasDerivAt C.transform (-(C.S T)) T := by
  have hchain : HasDerivAt (fun z => C.U (C.S z)) (T * C.S' T) T :=
    HasDerivAt.comp T (C.conjugate T) (C.hasDeriv_S T)
  have hid : HasDerivAt (fun z : ℝ => z) 1 T := hasDerivAt_id' T
  have hprod : HasDerivAt (fun z => z * C.S z) (C.S T + T * C.S' T) T := by
    convert hid.mul (C.hasDeriv_S T) using 1
    ring
  have h := hchain.sub hprod
  convert h using 1
  · ext z
    simp [transform]
  · ring

/-- A concrete quadratic Helmholtz conjugate pair: `U s = s^2/2`,
`S T = T`, so that `U'(S T) = T`.  This witnesses that the
`HelmholtzConjugate` interface is inhabited and that the envelope theorem is
not vacuous. -/
noncomputable def quadratic : HelmholtzConjugate where
  U := fun s => s ^ 2 / 2
  S := fun T => T
  S' := fun _ => 1
  hasDeriv_S := by
    intro T
    simpa using hasDerivAt_id' T
  conjugate := by
    intro T
    have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * T) T := by
      convert (hasDerivAt_id' T).pow 2 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((2 * T) / 2) T :=
      h.div_const 2
    convert h2 using 1
    ring

/-- The quadratic Helmholtz transform is $F(T)=-T^2/2$. -/
theorem quadratic_transform (T : ℝ) :
    quadratic.transform T = -(T ^ 2 / 2) := by
  simp [HelmholtzConjugate.transform, quadratic]
  ring

/-- The quadratic envelope identity at $T=2$: $F'(2)=-2=-S(2)$. -/
theorem quadratic_deriv_at_two :
    HasDerivAt quadratic.transform (-2) 2 := by
  have h := quadratic.hasDerivAt_transform 2
  convert h using 1
  simp [quadratic]

end HelmholtzConjugate

/-- A one-dimensional enthalpy conjugate pair: `U` is a potential on a
control coordinate, `V p` is the coordinate at which the conjugate variable
equals `-p` (the sign convention of pressure work, `p = -∂U/∂V`), and
`U'(V p) = -p`.

This is the local conjugacy condition for the Legendre transform
`H(p) = U(V p) + p V p`.  No global convexity or global invertibility is
assumed. -/
structure EnthalpyConjugate where
  /-- The potential, for example internal energy as a function of volume. -/
  U : ℝ → ℝ
  /-- The conjugate control map, for example volume as a function of
  pressure. -/
  V : ℝ → ℝ
  /-- Derivative of the control map. -/
  V' : ℝ → ℝ
  /-- The control map is differentiable with derivative `V'`. -/
  hasDeriv_V : ∀ p, HasDerivAt V (V' p) p
  /-- Conjugacy/stationarity condition `U'(V p) = -p`. -/
  conjugate : ∀ p, HasDerivAt U (-p) (V p)

namespace EnthalpyConjugate

variable (C : EnthalpyConjugate)

/-- The enthalpy-type Legendre transform $H(p)=U(V(p))+p\,V(p)$. -/
def transform (p : ℝ) : ℝ := C.U (C.V p) + p * C.V p

/-- **Enthalpy envelope theorem.**  If `V p` is a conjugate coordinate with
`U'(V p) = -p`, then the Legendre transform
$H(p)=U(V(p))+p\,V(p)$ has derivative $H'(p)=V(p)$, i.e.
$(\partial H/\partial p)=V$.

The hypothesis `U'(V p) = -p` is the local conjugacy relation
`p = -∂U/∂V`; global invertibility again requires a convexity domain and is
not assumed. -/
theorem hasDerivAt_transform (p : ℝ) :
    HasDerivAt C.transform (C.V p) p := by
  have hchain : HasDerivAt (fun z => C.U (C.V z)) ((-p) * C.V' p) p :=
    HasDerivAt.comp p (C.conjugate p) (C.hasDeriv_V p)
  have hid : HasDerivAt (fun z : ℝ => z) 1 p := hasDerivAt_id' p
  have hprod : HasDerivAt (fun z => z * C.V z) (C.V p + p * C.V' p) p := by
    convert hid.mul (C.hasDeriv_V p) using 1
    ring
  have h := hchain.add hprod
  convert h using 1
  · ext z
    simp [transform]
  · ring

/-- A concrete quadratic enthalpy conjugate pair: `U v = v^2/2`,
`V p = -p`, so that `U'(V p) = -p`. -/
noncomputable def quadratic : EnthalpyConjugate where
  U := fun v => v ^ 2 / 2
  V := fun p => -p
  V' := fun _ => -1
  hasDeriv_V := by
    intro p
    have h : HasDerivAt (fun z : ℝ => z) 1 p := hasDerivAt_id' p
    convert h.neg using 1
  conjugate := by
    intro p
    have h2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * (-p)) (-p) := by
      convert (hasDerivAt_id' (-p)).pow 2 using 1
      ring
    have h3 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) ((2 * (-p)) / 2) (-p) :=
      h2.div_const 2
    convert h3 using 1
    ring

/-- The quadratic enthalpy transform is $H(p)=-p^2/2$. -/
theorem quadratic_transform (p : ℝ) :
    quadratic.transform p = -(p ^ 2 / 2) := by
  simp [EnthalpyConjugate.transform, quadratic]
  ring

/-- The quadratic enthalpy envelope identity at $p=2$:
$H'(2)=-2=V(2)$. -/
theorem quadratic_deriv_at_two :
    HasDerivAt quadratic.transform (-2) 2 := by
  have h := quadratic.hasDerivAt_transform 2
  convert h using 1
  simp [quadratic]

end EnthalpyConjugate

end Legendre

/-
  Theory TH-000108 — Legendre Transformation of Thermodynamic Potentials
  (热力学势的 Legendre 变换)

  Statements module: the card-level differential identities, the
  natural-variable derivative corollaries, the kernel bridge, a concrete
  non-vacuous process, and a counterexample showing that the first-law
  hypothesis is essential.

  The main theorem `Legendre.Process.hasDerivAt_G` is proved in
  `Proofs/Basic.lean` from the definitions and the explicit first law.
  This module collects the card-facing statements and the non-triviality
  witnesses.

  Toolchain: leanprover/lean4:v4.36.0, mathlib v4.36.0, kernel-1.0.0.
-/

namespace Legendre

open scoped BigOperators

/-! ### Card-level forms of the three differential identities -/

/-- The Helmholtz differential identity, card form:
$dF=-S\,dT-p\,dV+\sum_i\mu_i\,dn_i$. -/
theorem helmholtz_differential {m : ℕ} (M : Process m) (t : ℝ) :
    HasDerivAt M.F (-(M.S t) * M.T' t - M.p t * M.V' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t :=
  M.hasDerivAt_F t

/-- The enthalpy differential identity, card form:
$dH=T\,dS+V\,dp+\sum_i\mu_i\,dn_i$. -/
theorem enthalpy_differential {m : ℕ} (M : Process m) (t : ℝ) :
    HasDerivAt M.H (M.T t * M.S' t + M.V t * M.p' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t :=
  M.hasDerivAt_H t

/-- The Gibbs differential identity, card form:
$dG=-S\,dT+V\,dp+\sum_i\mu_i\,dn_i$. -/
theorem gibbs_differential {m : ℕ} (M : Process m) (t : ℝ) :
    HasDerivAt M.G (-(M.S t) * M.T' t + M.V t * M.p' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t :=
  M.hasDerivAt_G t

/-- The three card differentials as one conjunction, matching the three
displayed formulas of the Theory Card. -/
theorem three_differentials {m : ℕ} (M : Process m) (t : ℝ) :
    (HasDerivAt M.F (-(M.S t) * M.T' t - M.p t * M.V' t +
        ∑ i : Fin m, M.μ i t * M.n' i t) t) ∧
      (HasDerivAt M.H (M.T t * M.S' t + M.V t * M.p' t +
        ∑ i : Fin m, M.μ i t * M.n' i t) t) ∧
      (HasDerivAt M.G (-(M.S t) * M.T' t + M.V t * M.p' t +
        ∑ i : Fin m, M.μ i t * M.n' i t) t) :=
  ⟨M.hasDerivAt_F t, M.hasDerivAt_H t, M.hasDerivAt_G t⟩

/-! ### Natural-variable derivatives at fixed variables -/

/-- $(\partial F/\partial T)_{V,n}=-S$: with volume and amounts fixed,
the Helmholtz differential is $-S\,dT$. -/
theorem helmholtz_T_derivative_fixed_volume {m : ℕ} (M : Process m) (t : ℝ)
    (hV : M.V' t = 0) (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.F (-(M.S t) * M.T' t) t :=
  M.hasDerivAt_F_fixed_volume t hV hn

/-- $(\partial G/\partial T)_{p,n}=-S$: with pressure and amounts fixed,
the Gibbs differential is $-S\,dT$. -/
theorem gibbs_T_derivative_fixed_pressure {m : ℕ} (M : Process m) (t : ℝ)
    (hp : M.p' t = 0) (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.G (-(M.S t) * M.T' t) t :=
  M.hasDerivAt_G_fixed_pressure_temperature t hp hn

/-- $(\partial G/\partial p)_{T,n}=V$: with temperature and amounts fixed,
the Gibbs differential is $V\,dp$. -/
theorem gibbs_p_derivative_fixed_temperature {m : ℕ} (M : Process m) (t : ℝ)
    (hT : M.T' t = 0) (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.G (M.V t * M.p' t) t :=
  M.hasDerivAt_G_fixed_temperature t hT hn

/-- $(\partial H/\partial S)_{p,n}=T$: with pressure and amounts fixed,
the enthalpy differential is $T\,dS$. -/
theorem enthalpy_S_derivative_fixed_pressure {m : ℕ} (M : Process m) (t : ℝ)
    (hp : M.p' t = 0) (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.H (M.T t * M.S' t) t :=
  M.hasDerivAt_H_fixed_pressure t hp hn

/-! ### Kernel bridge -/

/-- The pointwise potentials of a process satisfy the kernel's
`ThermodynamicPotentials` interface at any positive-temperature,
positive-pressure, positive-volume point. -/
theorem kernel_potentials {m : ℕ} (M : Process m) (t : ℝ) (hT : 0 < M.T t)
    (hp : 0 < M.p t) (hV : 0 < M.V t) :
    ChemLean.Kernel.ThermodynamicPotentials (M.toThermoState t hT hp hV) :=
  M.toThermoState_potentials t hT hp hV

/-- Kernel instantiation of `G = A + pV` for the process state.  The kernel
proof `ThermodynamicPotentials.gibbs_eq_helmholtz_add_PV` is reused. -/
theorem kernel_gibbs_eq_helmholtz_add_pV {m : ℕ} (M : Process m) (t : ℝ)
    (hT : 0 < M.T t) (hp : 0 < M.p t) (hV : 0 < M.V t) :
    (M.toThermoState t hT hp hV).G =
      (M.toThermoState t hT hp hV).A + M.p t * M.V t :=
  M.toThermoState_gibbs_eq_helmholtz_add_pV t hT hp hV

/-! ### A concrete non-vacuous process

The process has one component.  Its data are
$T(t)=2+t$, $p(t)=5+t$, $S(t)=t$, $V(t)=2$, $n_0(t)=t$, $\mu_0(t)=3$, and
$U(t)=5t+t^2/2$.  Then
$U'(t)=5+t=T S'-p V'+\mu_0 n_0'$, so the first law holds, and all four terms
of the differentials are active. -/

/-- A concrete one-component thermodynamic process satisfying the first law
with non-constant temperature, pressure and amounts. -/
noncomputable def exampleProcess : Process 1 where
  T := fun t => 2 + t
  T' := fun _ => 1
  p := fun t => 5 + t
  p' := fun _ => 1
  S := fun t => t
  S' := fun _ => 1
  V := fun _ => 2
  V' := fun _ => 0
  U := fun t => 5 * t + t ^ 2 / 2
  n := fun _ t => t
  n' := fun _ _ => 1
  μ := fun _ _ => 3
  hasDeriv_T := by
    intro t
    have h : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id' t
    convert h.const_add 2 using 1
  hasDeriv_p := by
    intro t
    have h : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id' t
    convert h.const_add 5 using 1
  hasDeriv_S := by
    intro t
    exact hasDerivAt_id' t
  hasDeriv_V := by
    intro t
    have h : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 t := hasDerivAt_const (x := t) (c := (2 : ℝ))
    simpa using h
  hasDeriv_n := by
    intro i t
    exact hasDerivAt_id' t
  first_law := by
    intro t
    have h1 : HasDerivAt (fun z : ℝ => 5 * z) 5 t := by
      convert (hasDerivAt_id' t).const_mul 5 using 1
      ring
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
      have hp : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
        convert (hasDerivAt_id' t).pow 2 using 1
        ring
      convert hp.div_const 2 using 1
      ring
    have h := h1.add h2
    convert h using 1
    simp
    ring

/-- The concrete process class is inhabited. -/
theorem exampleProcess_nonempty : Nonempty (Process 1) :=
  ⟨exampleProcess⟩

/-- Values of the concrete potentials at $t=3$:
$F(3)=9/2$. -/
theorem exampleProcess_F_three : exampleProcess.F 3 = 9 / 2 := by
  simp [Process.F, exampleProcess]
  norm_num

/-- Values of the concrete potentials at $t=3$:
$H(3)=71/2$. -/
theorem exampleProcess_H_three : exampleProcess.H 3 = 71 / 2 := by
  simp [Process.H, exampleProcess]
  norm_num

/-- Values of the concrete potentials at $t=3$:
$G(3)=41/2$. -/
theorem exampleProcess_G_three : exampleProcess.G 3 = 41 / 2 := by
  simp [Process.G, exampleProcess]
  norm_num

/-- Check of the Helmholtz differential at $t=3$: the derivative is
$-S(3)T'(3)-p(3)V'(3)+\mu_0(3)n_0'(3)=0$. -/
theorem exampleProcess_F_deriv_three :
    HasDerivAt exampleProcess.F 0 3 := by
  have h := exampleProcess.hasDerivAt_F 3
  convert h using 1
  simp [exampleProcess]

/-- Check of the enthalpy differential at $t=3$: the derivative is
$T(3)S'(3)+V(3)p'(3)+\mu_0(3)n_0'(3)=10$. -/
theorem exampleProcess_H_deriv_three :
    HasDerivAt exampleProcess.H 10 3 := by
  have h := exampleProcess.hasDerivAt_H 3
  convert h using 1
  simp [exampleProcess]
  ring

/-- Check of the Gibbs differential at $t=3$: the derivative is
$-S(3)T'(3)+V(3)p'(3)+\mu_0(3)n_0'(3)=2$. -/
theorem exampleProcess_G_deriv_three :
    HasDerivAt exampleProcess.G 2 3 := by
  have h := exampleProcess.hasDerivAt_G 3
  convert h using 1
  simp [exampleProcess]

/-- The concrete process satisfies the card's algebraic relation
$G=F+pV$ at $t=3$: both sides equal $41/2$. -/
theorem exampleProcess_G_eq_F_add_pV_three :
    exampleProcess.G 3 = exampleProcess.F 3 + exampleProcess.p 3 * exampleProcess.V 3 := by
  rw [exampleProcess_G_three, exampleProcess_F_three]
  norm_num [exampleProcess]

/-! ### The first law is essential -/

/-- Without the first law the Helmholtz differential identity fails.

Take the differentiable functions `U t = 2t`, `T t = 1`, `S t = t`,
`p t = 0`, `V t = 0`.  Then `F t = U t - T t * S t = t`, so `F'(3) = 1`.
The right-hand side of the claimed Helmholtz identity at `t = 3` is
`-S(3) * T'(3) - p(3) * V'(3) = 0`.  These are not equal; the first-law
hypothesis `U' = T S' - p V'` fails here because `U' = 2` while
`T S' = 1`.

This witnesses that the differential identities are not pure definitional
consequences of `F = U - TS` alone: the first law is genuinely used. -/
theorem helmholtz_identity_fails_without_first_law :
    ¬ HasDerivAt (fun t : ℝ => 2 * t - 1 * t) 0 3 := by
  have hfun : (fun t : ℝ => 2 * t - 1 * t) = fun t : ℝ => t := by
    ext t
    ring
  rw [hfun]
  intro h
  have h' : HasDerivAt (fun t : ℝ => t) 1 3 := hasDerivAt_id' 3
  have huniq := h.unique h'
  norm_num at huniq


end Legendre
