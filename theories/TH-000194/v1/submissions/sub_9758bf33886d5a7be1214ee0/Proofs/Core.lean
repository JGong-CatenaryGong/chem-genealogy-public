/-
  ChemLean.EHREN — Ehrenfest Theorem for Observable Expectation Values
  Core proof module.

  【中文】本模块证明：
  * `ehrenfest_core`：期望值时间导数的 Ehrenfest 恒等式
    $\frac{d}{dt}\langle A\rangle_t
      =\frac{i}{\hbar}\langle[H,A]\rangle_t+\langle\partial_tA\rangle_t$；
  * `expectation_partial_derivative_core`：显含时算符偏导的期望值
    由偏导算符的期望值给出；
  * `ehrenfest_static_core`：不含时可观测量 $A$ 的特例
    $\frac{d}{dt}\langle A\rangle_t
      =\frac{i}{\hbar}\langle[H,A]\rangle_t$；
  * `reducedPlanckConstant_pos`：$\hbar=h/(2\pi)>0$。

  [English] This module proves:
  * `ehrenfest_core`: the Ehrenfest identity for the time derivative of an
    expectation value,
    $\frac{d}{dt}\langle A\rangle_t
      =\frac{i}{\hbar}\langle[H,A]\rangle_t+\langle\partial_tA\rangle_t$;
  * `expectation_partial_derivative_core`: the partial-derivative expectation
    of a time-dependent operator is the expectation of its partial derivative;
  * `ehrenfest_static_core`: the time-independent-observable special case
    $\frac{d}{dt}\langle A\rangle_t
      =\frac{i}{\hbar}\langle[H,A]\rangle_t$;
  * `reducedPlanckConstant_pos`: $\hbar=h/(2\pi)>0$.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace ChemLean.EHREN

open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】**Ehrenfest 恒等式（内积形式）**。设 $H(t)$ 与 $A(t)$ 在公共稠密
定义域 $D$ 上对称，$\Psi$ 在 $t$ 处可微且导数为 $\Psi'$，并满足
$i\hbar\Psi'=H(t)\Psi(t)$。若 $\Psi(t),\Psi'\in D$、$A(t)\Psi(t)\in D$、
$H(t)\Psi(t)\in D$，且 $A(t)\Psi(t)$ 的时间导数为
$\partial_tA(t)\Psi(t)+A(t)\Psi'$，则
$$\frac{d}{dt}\langle\Psi(t),A(t)\Psi(t)\rangle
  =\frac{i}{\hbar}\langle\Psi(t),[H(t),A(t)]\Psi(t)\rangle
   +\langle\Psi(t),\partial_tA(t)\Psi(t)\rangle .$$

[English] **Ehrenfest identity (inner-product form)**. Suppose $H(t)$ and $A(t)$
are symmetric on a common dense domain $D$, $\Psi$ is differentiable at $t$ with
derivative $\Psi'$, and $i\hbar\Psi'=H(t)\Psi(t)$. If
$\Psi(t),\Psi'\in D$, $A(t)\Psi(t)\in D$, $H(t)\Psi(t)\in D$, and the time
derivative of $A(t)\Psi(t)$ is
$\partial_tA(t)\Psi(t)+A(t)\Psi'$, then
$$\frac{d}{dt}\langle\Psi(t),A(t)\Psi(t)\rangle
  =\frac{i}{\hbar}\langle\Psi(t),[H(t),A(t)]\Psi(t)\rangle
   +\langle\Psi(t),\partial_tA(t)\Psi(t)\rangle .$$ -/
theorem ehrenfest_core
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
    : HasDerivAt (fun s => ⟪Ψ s, Obs s (Ψ s)⟫)
        ((Complex.I / (ℏ : ℂ)) * ⟪Ψ t, opCommutator (Hamil t) (Obs t) (Ψ t)⟫
          + ⟪Ψ t, A_dot (Ψ t)⟫) t := by
  -- `hD` records the dense-domain hypothesis of the card; density is not needed
  -- for the pointwise algebraic identity. `hAderiv` identifies `A_dot` as the
  -- partial time derivative of `Obs`; the composite derivative is supplied by
  -- `hAcomp`. Neither is needed in the algebraic rewriting below.
  have hderiv : HasDerivAt (fun s => ⟪Ψ s, Obs s (Ψ s)⟫)
      (⟪Ψ t, A_dot (Ψ t) + Obs t Ψ'⟫ + ⟪Ψ', Obs t (Ψ t)⟫) t :=
    hΨ.inner ℂ hAcomp
  refine hderiv.congr_deriv ?_
  -- Solve iℏ Ψ' = H Ψ for Ψ' and expand the inner-product derivative.
  have hIℏ : Complex.I * (ℏ : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, hℏ.ne']
  have hΨ' : Ψ' = ((Complex.I * (ℏ : ℂ))⁻¹) • Hamil t (Ψ t) := by
    calc
      Ψ' = ((Complex.I * (ℏ : ℂ))⁻¹) • ((Complex.I * (ℏ : ℂ)) • Ψ') := by
        rw [inv_smul_smul₀ hIℏ]
      _ = ((Complex.I * (ℏ : ℂ))⁻¹) • Hamil t (Ψ t) := by rw [hSchr]
  have hc : ((Complex.I * (ℏ : ℂ))⁻¹) = -(Complex.I / (ℏ : ℂ)) := by
    field_simp [Complex.I_ne_zero, hℏ.ne']
    rw [Complex.I_sq]
    norm_num
  have hstar : (starRingEnd ℂ) (((Complex.I * (ℏ : ℂ))⁻¹)) = Complex.I / (ℏ : ℂ) := by
    rw [hc]
    simp [Complex.conj_I]
    ring
  rw [inner_add_right, ← hAsymm _ hψD _ hψ'D, hΨ']
  rw [inner_smul_right]
  rw [inner_smul_left]
  rw [hstar, hc]
  have hcomm : opCommutator (Hamil t) (Obs t) (Ψ t)
      = Hamil t (Obs t (Ψ t)) - Obs t (Hamil t (Ψ t)) := rfl
  rw [hcomm, inner_sub_right]
  rw [← hHsymm _ hψD _ hAψD]
  rw [← hAsymm _ hψD _ hHψD]
  ring

/-- 【中文】若 $A(t)$ 在 $D$ 上逐点时间可微且导数为 $\partial_tA(t)$，则对任意
$x\in D$，$\frac{d}{dt}\langle x,A(t)x\rangle
=\langle x,\partial_tA(t)x\rangle$。

[English] If $A(t)$ is pointwise time-differentiable on $D$ with derivative
$\partial_tA(t)$, then for every $x\in D$,
$\frac{d}{dt}\langle x,A(t)x\rangle
=\langle x,\partial_tA(t)x\rangle$. -/
theorem expectation_partial_derivative_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Obs : ℝ → H →ₗ[ℂ] H) (A_dot : H →ₗ[ℂ] H) (t : ℝ) (D : Submodule ℂ H)
    (hAderiv : ∀ x ∈ D, HasDerivAt (fun s => Obs s x) (A_dot x) t)
    (x : H) (hx : x ∈ D) :
    HasDerivAt (fun s => ⟪x, Obs s x⟫) (⟪x, A_dot x⟫) t := by
  simpa using (hasDerivAt_const (x := t) (c := x)).inner ℂ (hAderiv x hx)

/-- 【中文】**Ehrenfest 恒等式（不含时可观测量）**。设 $H,A$ 在 $D$ 上对称，
$\Psi$ 在 $t$ 处可微且 $i\hbar\Psi'=H\Psi(t)$；若
$\Psi(t),\Psi'\in D$、$A\Psi(t),H\Psi(t)\in D$，且 $A\Psi(t)$ 的时间导数为
$A\Psi'$，则
$$\frac{d}{dt}\langle A\rangle_t
  =\frac{i}{\hbar}\langle[H,A]\rangle_t.$$

[English] **Ehrenfest identity (time-independent observable)**. Suppose $H,A$
are symmetric on $D$ and $\Psi$ is differentiable at $t$ with
$i\hbar\Psi'=H\Psi(t)$; if $\Psi(t),\Psi'\in D$, $A\Psi(t),H\Psi(t)\in D$, and
the time derivative of $A\Psi(t)$ is $A\Psi'$, then
$$\frac{d}{dt}\langle A\rangle_t
  =\frac{i}{\hbar}\langle[H,A]\rangle_t.$$ -/
theorem ehrenfest_static_core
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
    : HasDerivAt (fun s => ⟪Ψ s, A (Ψ s)⟫)
        ((Complex.I / (ℏ : ℂ)) * ⟪Ψ t, opCommutator Ht A (Ψ t)⟫) t := by
  have hmain := ehrenfest_core (H := H) (ℏ := ℏ) hℏ D hD (fun _ => Ht) (fun _ => A)
    Ψ Ψ' 0 t hψD hψ'D hAψD hHψD hH_symm hA_symm hSchr hΨ
    (fun x _ => by simpa using (hasDerivAt_const (x := t) (c := A x)))
    (by simpa using hA_comp)
  simpa using hmain

/-- 【中文】约化 Planck 常量严格为正：$\hbar=h/(2\pi)>0$。
[English] The reduced Planck constant is strictly positive:
$\hbar=h/(2\pi)>0$. -/
theorem reducedPlanckConstant_pos (C : ChemLean.Kernel.PhysicalConstants) :
    0 < reducedPlanckConstant C := by
  unfold reducedPlanckConstant
  exact div_pos C.h_pos (mul_pos two_pos Real.pi_pos)

end

end ChemLean.EHREN
