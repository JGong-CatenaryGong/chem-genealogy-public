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
import Proofs.Basic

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
