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
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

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
