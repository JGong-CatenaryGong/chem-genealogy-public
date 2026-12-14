/-
  ChemLean.EHREN — Ehrenfest Theorem for Observable Expectation Values
  Position–momentum corollaries.

  【中文】本模块在 `CanonicalParticle` 的正则对易关系与公共不变稠密定义域
  假设下，证明：
  * `CanonicalParticle.hamiltonian_symmetric`：$H(t)=p^2/(2m)+V(t)$ 在 $D$ 上对称；
  * `CanonicalParticle.comm_hamiltonian_X`：$[H(t),x]=-(i\hbar/m)p$；
  * `CanonicalParticle.comm_hamiltonian_P`：$[H(t),p]=i\hbar\,\partial_xV(t)$；
  * `position_expectation_derivative_core`：
    $d\langle x\rangle/dt=\langle p\rangle/m$；
  * `momentum_expectation_derivative_core`：
    $d\langle p\rangle/dt=-\langle\partial_xV\rangle$。

  [English] Under the canonical commutation relations and the common invariant
  dense-domain hypotheses of `CanonicalParticle`, this module proves:
  * `CanonicalParticle.hamiltonian_symmetric`: $H(t)=p^2/(2m)+V(t)$ is symmetric
    on $D$;
  * `CanonicalParticle.comm_hamiltonian_X`: $[H(t),x]=-(i\hbar/m)p$;
  * `CanonicalParticle.comm_hamiltonian_P`:
    $[H(t),p]=i\hbar\,\partial_xV(t)$;
  * `position_expectation_derivative_core`:
    $d\langle x\rangle/dt=\langle p\rangle/m$;
  * `momentum_expectation_derivative_core`:
    $d\langle p\rangle/dt=-\langle\partial_xV\rangle$.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.Core

namespace ChemLean.EHREN

open scoped ComplexInnerProductSpace

noncomputable section

/-- 【中文】若 $PX-XP=c$ 在 $D$ 上成立，且 $P$ 保持 $D$，则
$P^2X-XP^2=2cP$ 在 $D$ 上成立。
[English] If $PX-XP=c$ on $D$ and $P$ maps $D$ into itself, then
$P^2X-XP^2=2cP$ on $D$. -/
lemma comp_sq_commutator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (P X : H →ₗ[ℂ] H) (c : ℂ)
    (h : ∀ x ∈ D, P (X x) - X (P x) = c • x)
    (hPD : ∀ x ∈ D, P x ∈ D)
    (x : H) (hx : x ∈ D) :
    P (P (X x)) - X (P (P x)) = (2 * c) • (P x) := by
  have hx' := h (P x) (hPD x hx)
  have hPx : P (P (X x)) = P (X (P x)) + c • (P x) := by
    have := congrArg P (sub_eq_iff_eq_add'.mp (h x hx))
    simpa using this
  have hXPP : X (P (P x)) = P (X (P x)) - c • (P x) := by
    rw [eq_sub_iff_add_eq]
    exact (sub_eq_iff_eq_add'.mp hx').symm
  calc
    P (P (X x)) - X (P (P x))
        = (P (P (X x)) - P (X (P x))) + (P (X (P x)) - X (P (P x))) := by abel
    _ = (c • (P x)) + (c • (P x)) := by
        rw [sub_eq_iff_eq_add'.mpr hPx, hx']
    _ = (2 * c) • (P x) := by
        rw [← add_smul]
        congr 1
        ring

namespace CanonicalParticle

/-- 【中文】把 $H(t)=p^2/(2m)+V(t)$ 作用于 $x$ 的显式形式。
[English] Explicit action of $H(t)=p^2/(2m)+V(t)$ on $x$. -/
lemma hamiltonian_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) (s : ℝ) (x : H) :
    C.hamiltonian s x =
      (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) • C.P (C.P x) + C.V s x := by
  rfl

/-- 【中文】哈密顿量保持公共定义域 $D$。
[English] The Hamiltonian maps the common domain $D$ into itself. -/
lemma hamiltonian_maps {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) (s : ℝ) {x : H} (hx : x ∈ C.D) :
    C.hamiltonian s x ∈ C.D := by
  rw [hamiltonian_apply]
  exact C.D.add_mem (C.D.smul_mem _ (C.P_maps _ (C.P_maps x hx))) (C.V_maps s x hx)

/-- 【中文】哈密顿量在 $D$ 上对称。
[English] The Hamiltonian is symmetric on $D$. -/
lemma hamiltonian_symmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) (s : ℝ) :
    SymmetricOn C.D (C.hamiltonian s) := by
  intro x hx y hy
  have hP1 := C.P_symm (C.P x) (C.P_maps x hx) y hy
  have hP2 := C.P_symm x hx (C.P y) (C.P_maps y hy)
  have hV := C.V_symm s x hx y hy
  have hcstar : (starRingEnd ℂ) (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ)
      = (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  calc
    ⟪C.hamiltonian s x, y⟫
        = (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) * ⟪C.P (C.P x), y⟫
            + ⟪C.V s x, y⟫ := by
          rw [hamiltonian_apply, inner_add_left, inner_smul_left, hcstar]
    _ = (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) * ⟪C.P x, C.P y⟫
            + ⟪x, C.V s y⟫ := by
          rw [hP1, hV]
    _ = (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) * ⟪x, C.P (C.P y)⟫
            + ⟪x, C.V s y⟫ := by
          rw [hP2]
    _ = ⟪x, C.hamiltonian s y⟫ := by
          rw [hamiltonian_apply, inner_add_right, inner_smul_right]

/-- 【中文】由 $[x,p]=i\hbar$ 得到 $[p,x]=-i\hbar$。
[English] From $[x,p]=i\hbar$ we obtain $[p,x]=-i\hbar$. -/
lemma comm_PX {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) {x : H} (hx : x ∈ C.D) :
    C.P (C.X x) - C.X (C.P x) = (-(Complex.I * (C.hbar : ℂ))) • x := by
  have h := C.comm_XP x hx
  calc
    C.P (C.X x) - C.X (C.P x) = -(C.X (C.P x) - C.P (C.X x)) := by abel
    _ = -((Complex.I * (C.hbar : ℂ)) • x) := by rw [h]
    _ = (-(Complex.I * (C.hbar : ℂ))) • x := by rw [← neg_smul]

/-- 【中文】位置算符的 Ehrenfest 对易子：
$[H(t),x]=-(i\hbar/m)p$ 在 $D$ 上成立。
[English] The Ehrenfest commutator of position:
$[H(t),x]=-(i\hbar/m)p$ on $D$. -/
lemma comm_hamiltonian_X {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) (s : ℝ) {x : H} (hx : x ∈ C.D) :
    opCommutator (C.hamiltonian s) C.X x
      = -((Complex.I * (C.hbar : ℂ)) / (C.mass : ℂ)) • C.P x := by
  have hPX : ∀ y ∈ C.D, C.P (C.X y) - C.X (C.P y)
      = (-(Complex.I * (C.hbar : ℂ))) • y := fun y hy => comm_PX C hy
  have hsq := comp_sq_commutator C.D C.P C.X (-(Complex.I * (C.hbar : ℂ)))
    hPX C.P_maps x hx
  have hVX := C.comm_VX s x hx
  have hHX : opCommutator (C.hamiltonian s) C.X x
      = (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) •
          (C.P (C.P (C.X x)) - C.X (C.P (C.P x)))
        + (C.V s (C.X x) - C.X (C.V s x)) := by
    simp only [opCommutator, LinearMap.sub_apply, LinearMap.comp_apply, hamiltonian_apply,
      map_add, map_smul]
    module
  rw [hHX, hsq, hVX, add_zero, smul_smul]
  have hm : (C.mass : ℂ) ≠ 0 := by
    exact_mod_cast C.mass_pos.ne'
  have hcoef : (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) *
        (2 * (-(Complex.I * (C.hbar : ℂ))))
      = -((Complex.I * (C.hbar : ℂ)) / (C.mass : ℂ)) := by
    push_cast
    field_simp [hm]
  rw [hcoef]

/-- 【中文】动量算符的 Ehrenfest 对易子：
$[H(t),p]=i\hbar\,\partial_xV(t)$ 在 $D$ 上成立。
[English] The Ehrenfest commutator of momentum:
$[H(t),p]=i\hbar\,\partial_xV(t)$ on $D$. -/
lemma comm_hamiltonian_P {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : CanonicalParticle H) (s : ℝ) {x : H} (hx : x ∈ C.D) :
    opCommutator (C.hamiltonian s) C.P x
      = (Complex.I * (C.hbar : ℂ)) • C.dV s x := by
  have hVP := C.comm_VP s x hx
  have hHX : opCommutator (C.hamiltonian s) C.P x
      = (((1 : ℝ) / (2 * C.mass) : ℝ) : ℂ) •
          (C.P (C.P (C.P x)) - C.P (C.P (C.P x)))
        + (C.V s (C.P x) - C.P (C.V s x)) := by
    simp only [opCommutator, LinearMap.sub_apply, LinearMap.comp_apply, hamiltonian_apply,
      map_add, map_smul]
    module
  rw [hHX, hVP]
  simp

end CanonicalParticle

/-- 【中文】**位置期望值的 Ehrenfest 关系**。在 `CanonicalParticle` 的正则对易
关系与公共不变稠密定义域假设下，若 $i\hbar\Psi'=H(t)\Psi(t)$，则
$$\frac{d}{dt}\langle x\rangle_t=\frac{\langle p\rangle_t}{m}.$$

[English] **Ehrenfest relation for the position expectation value**. Under the
canonical commutation relations and common invariant dense-domain hypotheses of
`CanonicalParticle`, if $i\hbar\Psi'=H(t)\Psi(t)$, then
$$\frac{d}{dt}\langle x\rangle_t=\frac{\langle p\rangle_t}{m}.$$ -/
theorem position_expectation_derivative_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : CanonicalParticle H)
    (Ψ : ℝ → H) (Ψ' : H) (t : ℝ)
    (hψD : Ψ t ∈ C.D) (hψ'D : Ψ' ∈ C.D)
    (hXcomp : HasDerivAt (fun s => C.X (Ψ s)) (C.X Ψ') t)
    (hΨ : HasDerivAt Ψ Ψ' t)
    (hSchr : (Complex.I * (C.hbar : ℂ)) • Ψ' = C.hamiltonian t (Ψ t))
    : HasDerivAt (fun s => ⟪Ψ s, C.X (Ψ s)⟫)
        ((⟪Ψ t, C.P (Ψ t)⟫) / (C.mass : ℂ)) t := by
  have hHψD : C.hamiltonian t (Ψ t) ∈ C.D := C.hamiltonian_maps t hψD
  have hXψD : C.X (Ψ t) ∈ C.D := C.X_maps _ hψD
  have hstat := ehrenfest_static_core (H := H) (ℏ := C.hbar) C.hbar_pos C.D C.dense
    (C.hamiltonian t) C.X Ψ Ψ' t hψD hψ'D hXψD hHψD
    (C.hamiltonian_symmetric t) C.X_symm hSchr hΨ hXcomp
  refine hstat.congr_deriv ?_
  rw [C.comm_hamiltonian_X t hψD, inner_smul_right]
  have hℏ : (C.hbar : ℂ) ≠ 0 := by
    exact_mod_cast C.hbar_pos.ne'
  have hm : (C.mass : ℂ) ≠ 0 := by
    exact_mod_cast C.mass_pos.ne'
  field_simp [hℏ, hm]
  rw [Complex.I_sq]
  ring

/-- 【中文】**动量期望值的 Ehrenfest 关系**。在 `CanonicalParticle` 的正则对易
关系与公共不变稠密定义域假设下，若 $i\hbar\Psi'=H(t)\Psi(t)$，则
$$\frac{d}{dt}\langle p\rangle_t
  =-\langle\partial_xV(t)\rangle_t.$$

[English] **Ehrenfest relation for the momentum expectation value**. Under the
canonical commutation relations and common invariant dense-domain hypotheses of
`CanonicalParticle`, if $i\hbar\Psi'=H(t)\Psi(t)$, then
$$\frac{d}{dt}\langle p\rangle_t
  =-\langle\partial_xV(t)\rangle_t.$$ -/
theorem momentum_expectation_derivative_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : CanonicalParticle H)
    (Ψ : ℝ → H) (Ψ' : H) (t : ℝ)
    (hψD : Ψ t ∈ C.D) (hψ'D : Ψ' ∈ C.D)
    (hPcomp : HasDerivAt (fun s => C.P (Ψ s)) (C.P Ψ') t)
    (hΨ : HasDerivAt Ψ Ψ' t)
    (hSchr : (Complex.I * (C.hbar : ℂ)) • Ψ' = C.hamiltonian t (Ψ t))
    : HasDerivAt (fun s => ⟪Ψ s, C.P (Ψ s)⟫)
        (-(⟪Ψ t, C.dV t (Ψ t)⟫)) t := by
  have hHψD : C.hamiltonian t (Ψ t) ∈ C.D := C.hamiltonian_maps t hψD
  have hPψD : C.P (Ψ t) ∈ C.D := C.P_maps _ hψD
  have hstat := ehrenfest_static_core (H := H) (ℏ := C.hbar) C.hbar_pos C.D C.dense
    (C.hamiltonian t) C.P Ψ Ψ' t hψD hψ'D hPψD hHψD
    (C.hamiltonian_symmetric t) C.P_symm hSchr hΨ hPcomp
  refine hstat.congr_deriv ?_
  rw [C.comm_hamiltonian_P t hψD, inner_smul_right]
  have hℏ : (C.hbar : ℂ) ≠ 0 := by
    exact_mod_cast C.hbar_pos.ne'
  field_simp [hℏ]
  rw [Complex.I_sq]
  ring

end

end ChemLean.EHREN
