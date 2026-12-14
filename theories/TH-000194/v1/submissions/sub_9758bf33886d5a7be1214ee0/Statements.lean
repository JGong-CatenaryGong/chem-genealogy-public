/-
  ChemLean.EHREN — Ehrenfest Theorem for Observable Expectation Values
  Statement layer.

  【中文】本模块把理论卡 TH-000194 的完整陈述组装为公开定理：
  * `ChemLean.EHREN.ehrenfest`：主定理（可观测期望值的 Ehrenfest 恒等式）；
  * `ChemLean.EHREN.expectation_partial_derivative`：显含时算符偏导期望值；
  * `ChemLean.EHREN.ehrenfest_static`：不含时可观测量的特例；
  * `ChemLean.EHREN.position_expectation_derivative`：
    $d\langle x\rangle/dt=\langle p\rangle/m$；
  * `ChemLean.EHREN.momentum_expectation_derivative`：
    $d\langle p\rangle/dt=-\langle\partial_xV\rangle$；
  * `ChemLean.EHREN.ehrenfest_twoLevel_witness`：二维具体实例，说明主定理假设
    可同时满足且对易子期望值非零。

  [English] This module assembles the full statement of theory card TH-000194
  into public theorems:
  * `ChemLean.EHREN.ehrenfest`: the primary theorem (the Ehrenfest identity for
    observable expectation values);
  * `ChemLean.EHREN.expectation_partial_derivative`: the partial-derivative
    expectation of a time-dependent operator;
  * `ChemLean.EHREN.ehrenfest_static`: the time-independent-observable special
    case;
  * `ChemLean.EHREN.position_expectation_derivative`:
    $d\langle x\rangle/dt=\langle p\rangle/m$;
  * `ChemLean.EHREN.momentum_expectation_derivative`:
    $d\langle p\rangle/dt=-\langle\partial_xV\rangle$;
  * `ChemLean.EHREN.ehrenfest_twoLevel_witness`: a concrete two-dimensional
    example showing the primary theorem's hypotheses are jointly satisfiable and
    the commutator expectation is nonzero.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

namespace ChemLean.EHREN

open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】**主定理：可观测期望值的 Ehrenfest 定理**。设复 Hilbert 空间中的
$\Psi(t)$ 在 $t$ 处可微、导数为 $\Psi'$，$\Psi(t),\Psi'\in D$，$D$ 稠密；
$H(t)$ 与 $A(t)$ 在 $D$ 上对称，$\Psi(t),A(t)\Psi(t),H(t)\Psi(t)\in D$，
且
$$i\hbar\Psi'=H(t)\Psi(t),\qquad
\frac{d}{dt}A(t)\Psi(t)=\partial_tA(t)\Psi(t)+A(t)\Psi'.$$
则
$$\frac{d}{dt}\langle A\rangle_t
  =\frac{i}{\hbar}\langle[H(t),A(t)]\rangle_t+\langle\partial_tA\rangle_t,$$
其中 $\langle A\rangle_t=\langle\Psi(t),A(t)\Psi(t)\rangle$，
$\langle\partial_tA\rangle_t=\langle\Psi(t),\partial_tA(t)\Psi(t)\rangle$。

[English] **Primary theorem: the Ehrenfest theorem for observable expectation
values**. Let $\Psi(t)$ in a complex Hilbert space be differentiable at $t$ with
derivative $\Psi'$, with $\Psi(t),\Psi'\in D$ and $D$ dense; let $H(t)$ and
$A(t)$ be symmetric on $D$, with $\Psi(t),A(t)\Psi(t),H(t)\Psi(t)\in D$, and
suppose
$$i\hbar\Psi'=H(t)\Psi(t),\qquad
\frac{d}{dt}A(t)\Psi(t)=\partial_tA(t)\Psi(t)+A(t)\Psi'.$$
Then
$$\frac{d}{dt}\langle A\rangle_t
  =\frac{i}{\hbar}\langle[H(t),A(t)]\rangle_t+\langle\partial_tA\rangle_t,$$
where $\langle A\rangle_t=\langle\Psi(t),A(t)\Psi(t)\rangle$ and
$\langle\partial_tA\rangle_t=\langle\Psi(t),\partial_tA(t)\Psi(t)\rangle$. -/
theorem ehrenfest
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ℏ : ℝ) (hℏ : 0 < ℏ)
    (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (Hamil : ℝ → H →ₗ[ℂ] H) (Obs : ℝ → H →ₗ[ℂ] H)
    (Ψ : ℝ → H) (Ψ' : H) (A_dot : H →ₗ[ℂ] H) (t : ℝ)
    (hψD : Ψ t ∈ D) (hψ'D : Ψ' ∈ D)
    (hAψD : Obs t (Ψ t) ∈ D) (hHψD : Hamil t (Ψ t) ∈ D)
    (hHsymm : SymmetricOn D (Hamil t))
    (hAsymm : SymmetricOn D (Obs t))
    (hSchr : (Complex.I * (ℏ : ℂ)) • Ψ' = Hamil t (Ψ t))
    (hΨ : HasDerivAt Ψ Ψ' t)
    (hAderiv : ∀ x ∈ D, HasDerivAt (fun s => Obs s x) (A_dot x) t)
    (hAcomp : HasDerivAt (fun s => Obs s (Ψ s)) (A_dot (Ψ t) + Obs t Ψ') t)
    : HasDerivAt (fun s => expectation (Obs s) (Ψ s))
        ((Complex.I / (ℏ : ℂ)) * expectation (opCommutator (Hamil t) (Obs t)) (Ψ t)
          + partialExpectation A_dot (Ψ t)) t := by
  simpa [expectation, partialExpectation] using
    ehrenfest_core (H := H) (ℏ := ℏ) hℏ D hD Hamil Obs Ψ Ψ' A_dot t hψD hψ'D
      hAψD hHψD hHsymm hAsymm hSchr hΨ hAderiv hAcomp

/-- 【中文】显含时算符偏导的期望值由偏导算符的期望值给出：
$\frac{d}{dt}\langle x,A(t)x\rangle
=\langle x,\partial_tA(t)x\rangle$。
[English] The partial-derivative expectation of a time-dependent operator is the
expectation of its partial derivative:
$\frac{d}{dt}\langle x,A(t)x\rangle
=\langle x,\partial_tA(t)x\rangle$. -/
theorem expectation_partial_derivative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Obs : ℝ → H →ₗ[ℂ] H) (A_dot : H →ₗ[ℂ] H) (t : ℝ) (D : Submodule ℂ H)
    (hAderiv : ∀ x ∈ D, HasDerivAt (fun s => Obs s x) (A_dot x) t)
    (x : H) (hx : x ∈ D) :
    HasDerivAt (fun s => expectation (Obs s) x) (partialExpectation A_dot x) t := by
  simpa [expectation, partialExpectation] using
    expectation_partial_derivative_core Obs A_dot t D hAderiv x hx

/-- 【中文】不含时可观测量的 Ehrenfest 特例：
$\frac{d}{dt}\langle A\rangle_t=\frac{i}{\hbar}\langle[H,A]\rangle_t$。

[English] Ehrenfest special case for a time-independent observable:
$\frac{d}{dt}\langle A\rangle_t=\frac{i}{\hbar}\langle[H,A]\rangle_t$. -/
theorem ehrenfest_static
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ℏ : ℝ) (hℏ : 0 < ℏ)
    (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (Ht A : H →ₗ[ℂ] H) (Ψ : ℝ → H) (Ψ' : H) (t : ℝ)
    (hψD : Ψ t ∈ D) (hψ'D : Ψ' ∈ D)
    (hAψD : A (Ψ t) ∈ D) (hHψD : Ht (Ψ t) ∈ D)
    (hH_symm : SymmetricOn D Ht) (hA_symm : SymmetricOn D A)
    (hSchr : (Complex.I * (ℏ : ℂ)) • Ψ' = Ht (Ψ t))
    (hΨ : HasDerivAt Ψ Ψ' t)
    (hA_comp : HasDerivAt (fun s => A (Ψ s)) (A Ψ') t)
    : HasDerivAt (fun s => expectation A (Ψ s))
        ((Complex.I / (ℏ : ℂ)) * expectation (opCommutator Ht A) (Ψ t)) t := by
  simpa [expectation] using
    ehrenfest_static_core (H := H) (ℏ := ℏ) hℏ D hD Ht A Ψ Ψ' t hψD hψ'D
      hAψD hHψD hH_symm hA_symm hSchr hΨ hA_comp

/-- 【中文】**位置期望值的 Ehrenfest 关系**：
$d\langle x\rangle/dt=\langle p\rangle/m$。
[English] **Ehrenfest relation for the position expectation value**:
$d\langle x\rangle/dt=\langle p\rangle/m$. -/
theorem position_expectation_derivative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : CanonicalParticle H)
    (Ψ : ℝ → H) (Ψ' : H) (t : ℝ)
    (hψD : Ψ t ∈ C.D) (hψ'D : Ψ' ∈ C.D)
    (hXcomp : HasDerivAt (fun s => C.X (Ψ s)) (C.X Ψ') t)
    (hΨ : HasDerivAt Ψ Ψ' t)
    (hSchr : (Complex.I * (C.hbar : ℂ)) • Ψ' = C.hamiltonian t (Ψ t))
    : HasDerivAt (fun s => expectation C.X (Ψ s))
        (expectation C.P (Ψ t) / (C.mass : ℂ)) t := by
  simpa [expectation] using
    position_expectation_derivative_core (H := H) C Ψ Ψ' t hψD hψ'D hXcomp hΨ hSchr

/-- 【中文】**动量期望值的 Ehrenfest 关系**：
$d\langle p\rangle/dt=-\langle\partial_xV\rangle$。
[English] **Ehrenfest relation for the momentum expectation value**:
$d\langle p\rangle/dt=-\langle\partial_xV\rangle$. -/
theorem momentum_expectation_derivative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : CanonicalParticle H)
    (Ψ : ℝ → H) (Ψ' : H) (t : ℝ)
    (hψD : Ψ t ∈ C.D) (hψ'D : Ψ' ∈ C.D)
    (hPcomp : HasDerivAt (fun s => C.P (Ψ s)) (C.P Ψ') t)
    (hΨ : HasDerivAt Ψ Ψ' t)
    (hSchr : (Complex.I * (C.hbar : ℂ)) • Ψ' = C.hamiltonian t (Ψ t))
    : HasDerivAt (fun s => expectation C.P (Ψ s))
        (-expectation (C.dV t) (Ψ t)) t := by
  simpa [expectation] using
    momentum_expectation_derivative_core (H := H) C Ψ Ψ' t hψD hψ'D hPcomp hΨ hSchr

/-- 【中文】**二维非平凡性检验**。在 $\mathbb C^2$ 上取
$H=\mathrm{diag}(0,1)$、$A$ 为交换算符、$\Psi(t)=(1,i+t)$，
则主定理的全部假设在 $t=0$ 成立，且
$\langle[\,H,A\,]\rangle=-2i$，从而
$\frac{d}{dt}\langle A\rangle\big|_{t=0}=2$。

[English] **Two-dimensional nontriviality check**. On $\mathbb C^2$ take
$H=\mathrm{diag}(0,1)$, $A$ the swap operator, and $\Psi(t)=(1,i+t)$. All
hypotheses of the primary theorem hold at $t=0$, and
$\langle[\,H,A\,]\rangle=-2i$, so
$\frac{d}{dt}\langle A\rangle\big|_{t=0}=2$. -/
theorem ehrenfest_twoLevel_witness :
    HasDerivAt (fun s : ℝ => expectation twoLevelSwapOp (twoLevelTraj s)) (2 : ℂ) 0 := by
  have hmain := ehrenfest (H := TwoLevel) (ℏ := (1 : ℝ)) (by norm_num)
    (⊤ : Submodule ℂ TwoLevel)
    (by rw [Submodule.top_coe]; exact dense_univ)
    (fun _ => twoLevelDiagOp) (fun _ => twoLevelSwapOp)
    twoLevelTraj twoLevelPsi1 (0 : TwoLevel →ₗ[ℂ] TwoLevel) 0
    (by simp) (by simp) (by simp) (by simp)
    twoLevelDiagOp_symmetric twoLevelSwapOp_symmetric
    (by simpa [twoLevelTraj] using twoLevel_schrodinger_at_zero)
    (twoLevelTraj_hasDerivAt 0)
    (fun x _ => by
      simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := twoLevelSwapOp x)))
    (by simpa using twoLevelSwapTraj_hasDerivAt 0)
  have hval : (Complex.I / ((1 : ℝ) : ℂ)) *
        expectation (opCommutator twoLevelDiagOp twoLevelSwapOp) (twoLevelTraj 0)
        + partialExpectation (0 : TwoLevel →ₗ[ℂ] TwoLevel) (twoLevelTraj 0) = 2 := by
    have htraj0 : twoLevelTraj 0 = twoLevelPsi0 := by
      simp [twoLevelTraj]
    rw [htraj0, twoLevel_commutator_expectation]
    simp [partialExpectation]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  exact hmain.congr_deriv hval

/-- 【中文】**含时可观测量的非平凡性检验**。在 $\mathbb C^2$ 上取 $H=0$、
$\Psi(t)=\psi_0$ 常值、$A(t)=t\,\mathrm{id}$，则主定理在 $t=0$ 的全部假设成立，
且 $\partial_tA(0)=\mathrm{id}$ 给出
$rac{d}{dt}\langle A
angleig|_{t=0}=\langle\psi_0,\psi_0
angle=2$，
说明偏导项确实非零。

[English] **Nontriviality check for a time-dependent observable**. On
$\mathbb C^2$ take $H=0$, $\Psi(t)=\psi_0$ constant, and
$A(t)=t\,\mathrm{id}$. All hypotheses of the primary theorem hold at $t=0$, and
$\partial_tA(0)=\mathrm{id}$ gives
$rac{d}{dt}\langle A
angleig|_{t=0}=\langle\psi_0,\psi_0
angle=2$,
showing that the partial-derivative term is genuinely nonzero. -/
theorem ehrenfest_timeDependent_witness :
    HasDerivAt (fun s : ℝ => expectation (twoLevelScalarObs s) twoLevelPsi0) (2 : ℂ) 0 := by
  have hmain := ehrenfest (H := TwoLevel) (ℏ := (1 : ℝ)) (by norm_num)
    (⊤ : Submodule ℂ TwoLevel)
    (by rw [Submodule.top_coe]; exact dense_univ)
    (fun _ => (0 : TwoLevel →ₗ[ℂ] TwoLevel))
    (fun s => twoLevelScalarObs s)
    (fun _ => twoLevelPsi0) (0 : TwoLevel)
    (LinearMap.id : TwoLevel →ₗ[ℂ] TwoLevel) 0
    (by simp) (by simp) (by simp) (by simp)
    (by intro x hx y hy; simp)
    (by intro x hx y hy; simp [twoLevelScalarObs])
    (by simp)
    (hasDerivAt_const (x := (0 : ℝ)) (c := twoLevelPsi0))
    (fun x _ => by simpa [twoLevelScalarObs] using twoLevelScalarObs_hasDerivAt x)
    (by simpa [twoLevelScalarObs] using twoLevelScalarObs_hasDerivAt twoLevelPsi0)
  have hval : (Complex.I / ((1 : ℝ) : ℂ)) *
        expectation (opCommutator (0 : TwoLevel →ₗ[ℂ] TwoLevel)
          (twoLevelScalarObs 0)) twoLevelPsi0
        + partialExpectation (LinearMap.id : TwoLevel →ₗ[ℂ] TwoLevel) twoLevelPsi0 = 2 := by
    have hzero : expectation (opCommutator (0 : TwoLevel →ₗ[ℂ] TwoLevel)
        (twoLevelScalarObs 0)) twoLevelPsi0 = 0 := by
      simp [expectation, opCommutator, twoLevelScalarObs]
    have hpart : partialExpectation (LinearMap.id : TwoLevel →ₗ[ℂ] TwoLevel) twoLevelPsi0
        = expectation (LinearMap.id : TwoLevel →ₗ[ℂ] TwoLevel) twoLevelPsi0 := rfl
    rw [hzero, hpart, twoLevel_self_expectation]
    simp
  exact hmain.congr_deriv hval

end

end ChemLean.EHREN
