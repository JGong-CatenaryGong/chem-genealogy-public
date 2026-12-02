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
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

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
