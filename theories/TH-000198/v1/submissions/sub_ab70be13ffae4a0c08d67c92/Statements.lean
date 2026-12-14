/-
  Main statements for TH-000198: Degenerate Stationary Perturbation Theory
  and Good States (DPT).
-/

import Definitions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Module

open scoped InnerProductSpace Topology
open Filter
open ComplexConjugate

namespace DPT

noncomputable section

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### Projected diagonalization and good-state bases -/

/-- **Projected diagonalization (good-state basis).**  For a Hermitian
    operator `H0` with degenerate eigenspace `D` of dimension `n` and a
    Hermitian perturbation `V`, the compressed operator `P V P` restricted to
    `D` has an orthonormal basis of eigenvectors `g_a` with real eigenvalues
    `v_a`. -/
theorem exists_goodStateBasis
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (hV : V.IsSymmetric)
    (E0 : ℝ) {n : ℕ} (hn : Module.finrank ℂ (degEigenspace H0 E0) = n) :
    ∃ (g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)) (v : Fin n → ℝ),
      IsGoodStateBasis (degEigenspace H0 E0) V g v := by
  let D := degEigenspace H0 E0
  let A := projectedPerturbation D V
  have hA : A.IsSymmetric := projectedPerturbation_isSymmetric hV
  refine ⟨hA.eigenvectorBasis hn, hA.eigenvalues hn, ?_⟩
  intro a
  simpa [A, D, IsGoodStateBasis] using hA.apply_eigenvectorBasis hn a

/-- The good states from `exists_goodStateBasis` are genuine good states
    (membership, nonzero and projected eigenvector equation). -/
theorem goodStateBasis_spec
    {H0 V : E →ₗ[ℂ] E} (hV : V.IsSymmetric)
    (E0 : ℝ) {n : ℕ} (hn : Module.finrank ℂ (degEigenspace H0 E0) = n)
    (g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)) (v : Fin n → ℝ)
    (hgood : IsGoodStateBasis (degEigenspace H0 E0) V g v) (a : Fin n) :
    IsGoodState (degEigenspace H0 E0) V (v a) (g a : E) := by
  refine ⟨(g a).prop, ?_, ?_⟩
  · intro h0
    exact (g.toBasis.ne_zero a) (Subtype.ext h0)
  · have h := goodEq_of_isGoodStateBasis hgood a
    rw [compressedOperator_apply_of_mem V (g a).prop] at h ⊢
    exact h

end Basic

end

end DPT

namespace DPT

noncomputable section

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Differentiating a linear map composed with a differentiable curve. -/
lemma hasDerivAt_linearMap_comp
    (L : E →ₗ[ℂ] E) {ψ : ℝ → E} {ψ' : E} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun lam : ℝ => L (ψ lam)) (L ψ') x := by
  let LC : E →L[ℂ] E := L.toContinuousLinearMap
  let LR : E →L[ℝ] E := LC.restrictScalars ℝ
  have hL : HasFDerivAt (fun y : E => L y) LR (ψ x) := by
    simpa [LR, LC] using LR.hasFDerivAt
  exact hL.comp_hasDerivAt x hψ

/-- The embedding `λ ↦ (λ : ℂ)` has derivative `1` at `0`. -/
lemma hasDerivAt_ofReal_id_z {x : ℝ} : HasDerivAt (fun lam : ℝ => (lam : ℂ)) 1 x := by
  have h := HasDerivAt.ofReal_comp (f := fun y : ℝ => y) (u := (1 : ℝ)) (z := x)
    (hasDerivAt_id x)
  simpa using h

lemma hasDerivAt_ofReal_id : HasDerivAt (fun lam : ℝ => (lam : ℂ)) 1 0 :=
  hasDerivAt_ofReal_id_z

/-- Differentiating the eigenbranch equation once at `λ = 0` gives the
    first-order Rayleigh–Schrödinger equation. -/
lemma first_order_equation_of_branch
    {H0 V : E →ₗ[ℂ] E}
    {Efun : ℝ → ℝ} {ψ : ℝ → E} {E0 E1 : ℝ} {ψ1 : E}
    (hbranch : IsEigenbranch H0 V Efun ψ)
    (hE0 : Efun 0 = E0)
    (hE : HasDerivAt Efun E1 0) (hψ : HasDerivAt ψ ψ1 0) :
    H0 ψ1 + V (ψ 0) = (E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ 0 := by
  have hL0 : HasDerivAt (fun lam : ℝ => H0 (ψ lam)) (H0 ψ1) 0 :=
    hasDerivAt_linearMap_comp H0 hψ
  have hV0 : HasDerivAt (fun lam : ℝ => V (ψ lam)) (V ψ1) 0 :=
    hasDerivAt_linearMap_comp V hψ
  have hlam0 : HasDerivAt (fun lam : ℝ => (lam : ℂ) • V (ψ lam)) (V (ψ 0)) 0 := by
    have h := hasDerivAt_ofReal_id.smul hV0
    have h' : HasDerivAt (fun lam : ℝ => (lam : ℂ) • V (ψ lam))
        ((0 : ℂ) • V ψ1 + (1 : ℂ) • V (ψ 0)) 0 := h
    convert h' using 1
    simp
  have hL : HasDerivAt (fun lam : ℝ => perturbedOp H0 V lam (ψ lam))
      (H0 ψ1 + V (ψ 0)) 0 := by
    have hsum := hL0.add hlam0
    have hsum' : HasDerivAt
        (fun lam : ℝ => H0 (ψ lam) + (lam : ℂ) • V (ψ lam))
        (H0 ψ1 + V (ψ 0)) 0 := by
      have hfun : (fun lam : ℝ => H0 (ψ lam) + (lam : ℂ) • V (ψ lam)) =
          (fun lam : ℝ => H0 (ψ lam)) + (fun lam : ℝ => (lam : ℂ) • V (ψ lam)) := rfl
      rw [hfun]
      exact hsum
    simpa [perturbedOp] using hsum'
  have hEc : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ)) (E1 : ℂ) 0 :=
    hE.ofReal_comp
  have hR : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ) • ψ lam)
      ((E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ 0) 0 := by
    have h := hEc.smul hψ
    have h' : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ) • ψ lam)
        ((Efun 0 : ℂ) • ψ1 + (E1 : ℂ) • ψ 0) 0 := h
    simpa [hE0] using h'
  have hR' : HasDerivAt (fun lam : ℝ => perturbedOp H0 V lam (ψ lam))
      ((E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ 0) 0 := by
    refine hR.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall (fun lam => (hbranch lam))
  exact hL.unique hR'

/-- The zeroth-order vector of any differentiable eigenbranch lies in the
    unperturbed eigenspace `D = ker (H0 - E0)`. -/
lemma branch_zeroth_mem_degEigenspace
    {H0 V : E →ₗ[ℂ] E} {Efun : ℝ → ℝ} {ψ : ℝ → E} {E0 : ℝ}
    (hbranch : IsEigenbranch H0 V Efun ψ) (hE0 : Efun 0 = E0) :
    ψ 0 ∈ degEigenspace H0 E0 := by
  have h0 := hbranch 0
  have hEq : H0 (ψ 0) = (E0 : ℂ) • ψ 0 := by
    simpa [perturbedOp, hE0] using h0
  exact Module.End.mem_eigenspace_iff.mpr hEq

/-- **First-order good-state equation along a branch.**  If a differentiable
    eigenbranch has zeroth-order vector `ψ(0)` in the eigenspace `D` and first
    energy derivative `E'(0) = E1`, then `P V P ψ(0) = E1 ψ(0)`.  Thus the
    limiting state is necessarily a good state, not an arbitrary vector of
    `D`. -/
theorem first_order_projected_equation
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric)
    {Efun : ℝ → ℝ} {ψ : ℝ → E} {E0 E1 : ℝ} {ψ1 : E}
    (hbranch : IsEigenbranch H0 V Efun ψ)
    (hE0 : Efun 0 = E0)
    (hE : HasDerivAt Efun E1 0) (hψ : HasDerivAt ψ ψ1 0) :
    compressedOperator (degEigenspace H0 E0) V (ψ 0) = (E1 : ℂ) • ψ 0 := by
  let D := degEigenspace H0 E0
  change compressedOperator D V (ψ 0) = (E1 : ℂ) • ψ 0
  have hψ0mem : ψ 0 ∈ D := branch_zeroth_mem_degEigenspace hbranch hE0
  have h1 := first_order_equation_of_branch hbranch hE0 hE hψ
  have hP := congrArg (fun x : E => D.starProjection x) h1
  have hH0ψ1 : D.starProjection (H0 ψ1) = (E0 : ℂ) • D.starProjection ψ1 := by
    simpa [D] using starProjection_H0_apply hH0 E0 ψ1
  have hPψ0 : D.starProjection (ψ 0) = ψ 0 := by
    simpa using (starProjection_eq_self_of_mem (D := D) hψ0mem)
  -- simplify the projected identity
  have hproj : D.starProjection (H0 ψ1) + D.starProjection (V (ψ 0)) =
      (E0 : ℂ) • D.starProjection ψ1 + (E1 : ℂ) • D.starProjection (ψ 0) := by
    simpa [map_add, map_smul] using hP
  rw [hH0ψ1, hPψ0] at hproj
  have hcancel : D.starProjection (V (ψ 0)) = (E1 : ℂ) • ψ 0 := by
    have := congrArg (fun x : E => x - (E0 : ℂ) • D.starProjection ψ1) hproj
    simpa [add_sub_cancel_left, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  -- rewrite `compressedOperator D V (ψ 0)`
  have hcomp : compressedOperator D V (ψ 0) = D.starProjection (V (ψ 0)) :=
    compressedOperator_apply_of_mem V hψ0mem
  rw [hcomp, hcancel]

/-- If a differentiable eigenbranch approaches a good state `g_a` with
    projected eigenvalue `v_a`, then its first energy derivative equals
    `v_a`. -/
theorem first_order_energy_eq_goodState
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric)
    {Efun : ℝ → ℝ} {ψ : ℝ → E} {E0 E1 v_a : ℝ} {ψ1 : E}
    (hbranch : IsEigenbranch H0 V Efun ψ)
    (hE0 : Efun 0 = E0)
    (hE : HasDerivAt Efun E1 0) (hψ : HasDerivAt ψ ψ1 0)
    (hgood : IsGoodState (degEigenspace H0 E0) V v_a (ψ 0)) :
    E1 = v_a := by
  have hproj := first_order_projected_equation hH0 hbranch hE0 hE hψ
  have hcomp := hgood.2.2
  have hψ0ne : ψ 0 ≠ 0 := hgood.2.1
  have hEq : (E1 : ℂ) • ψ 0 = (v_a : ℂ) • ψ 0 := by
    rw [← hproj, hcomp]
  have hsub : ((E1 : ℂ) - (v_a : ℂ)) • ψ 0 = 0 := by
    rw [sub_smul, hEq, sub_self]
  have hscalar : (E1 : ℂ) - (v_a : ℂ) = 0 := by
    exact (smul_eq_zero.mp hsub).resolve_right hψ0ne
  have hcast : (E1 : ℂ) = (v_a : ℂ) := sub_eq_zero.mp hscalar
  exact Complex.ofReal_injective hcast

end FirstOrder

end

end DPT

namespace DPT

noncomputable section

section SecondOrderCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- General derivative of `λ ↦ H0 (ψ λ) + λ V (ψ λ)`. -/
lemma hasDerivAt_branch_lhs_general
    (H0 V : E →ₗ[ℂ] E) {ψ : ℝ → E} {ψ' : E} {x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun lam : ℝ => perturbedOp H0 V lam (ψ lam))
      (H0 ψ' + (V (ψ x) + (x : ℂ) • V ψ')) x := by
  have hL0 : HasDerivAt (fun lam : ℝ => H0 (ψ lam)) (H0 ψ') x :=
    hasDerivAt_linearMap_comp H0 hψ
  have hV0 : HasDerivAt (fun lam : ℝ => V (ψ lam)) (V ψ') x :=
    hasDerivAt_linearMap_comp V hψ
  have hlam : HasDerivAt (fun lam : ℝ => (lam : ℂ)) (1 : ℂ) x :=
    hasDerivAt_ofReal_id_z
  have hprod : HasDerivAt (fun lam : ℝ => (lam : ℂ) • V (ψ lam))
      ((x : ℂ) • V ψ' + V (ψ x)) x := by
    have h := hlam.smul hV0
    have h' : HasDerivAt (fun lam : ℝ => (lam : ℂ) • V (ψ lam))
        ((x : ℂ) • V ψ' + (1 : ℂ) • V (ψ x)) x := h
    simpa using h'
  have hsum := hL0.add hprod
  have hsum' : HasDerivAt
      (fun lam : ℝ => H0 (ψ lam) + (lam : ℂ) • V (ψ lam))
      (H0 ψ' + ((x : ℂ) • V ψ' + V (ψ x))) x := by
    have hfun : (fun lam : ℝ => H0 (ψ lam) + (lam : ℂ) • V (ψ lam)) =
        (fun lam : ℝ => H0 (ψ lam)) + (fun lam : ℝ => (lam : ℂ) • V (ψ lam)) := rfl
    rw [hfun]
    exact hsum
  have hre : H0 ψ' + ((x : ℂ) • V ψ' + V (ψ x)) =
      H0 ψ' + (V (ψ x) + (x : ℂ) • V ψ') := by
    rw [add_comm ((x : ℂ) • V ψ')]
  rw [hre] at hsum'
  simpa [perturbedOp] using hsum'

/-- General derivative of `λ ↦ E(λ) ψ(λ)`. -/
lemma hasDerivAt_branch_rhs_general
    {Efun : ℝ → ℝ} {E' : ℝ} {ψ : ℝ → E} {ψ' : E} {x : ℝ}
    (hE : HasDerivAt Efun E' x) (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun lam : ℝ => (Efun lam : ℂ) • ψ lam)
      ((Efun x : ℂ) • ψ' + (E' : ℂ) • ψ x) x := by
  have hEc : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ)) (E' : ℂ) x :=
    hE.ofReal_comp
  have h := hEc.smul hψ
  have h' : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ) • ψ lam)
      ((Efun x : ℂ) • ψ' + (E' : ℂ) • ψ x) x := h
  exact h'

/-- Pointwise derivative formula for the branch residual. -/
lemma deriv_branchResidual_eq
    (H0 V : E →ₗ[ℂ] E) (Efun : ℝ → ℝ) (ψ : ℝ → E) {x : ℝ}
    (hE : DifferentiableAt ℝ Efun x) (hψ : DifferentiableAt ℝ ψ x) :
    deriv (branchResidual H0 V Efun ψ) x =
      H0 (deriv ψ x) + (V (ψ x) + (x : ℂ) • V (deriv ψ x)) -
        ((Efun x : ℂ) • deriv ψ x + ((deriv Efun x : ℝ) : ℂ) • ψ x) := by
  have hL := hasDerivAt_branch_lhs_general H0 V hψ.hasDerivAt
  have hR := hasDerivAt_branch_rhs_general hE.hasDerivAt hψ.hasDerivAt
  have hF := hL.sub hR
  have hfeq : branchResidual H0 V Efun ψ =
      (fun lam : ℝ => perturbedOp H0 V lam (ψ lam)) -
        (fun lam : ℝ => (Efun lam : ℂ) • ψ lam) := by
    funext lam
    rfl
  rw [hfeq]
  exact hF.deriv

/-- Derivative at `0` of the explicit residual derivative function. -/
lemma deriv_residualDerivFun_at_zero
    (H0 V : E →ₗ[ℂ] E) (Efun : ℝ → ℝ) (ψ : ℝ → E)
    {E0 E1 E2 : ℝ} {ψ0 ψ1 ψ2 : E}
    (hE0 : Efun 0 = E0) (hE1 : HasDerivAt Efun E1 0)
    (hE2 : HasDerivAt (deriv Efun) E2 0)
    (hψ0 : ψ 0 = ψ0) (hψ1 : HasDerivAt ψ ψ1 0)
    (hψ2 : HasDerivAt (deriv ψ) ψ2 0)
    (hEderiv0 : deriv Efun 0 = E1) (hψderiv0 : deriv ψ 0 = ψ1) :
    deriv (fun lam : ℝ =>
      H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam)) -
        ((Efun lam : ℂ) • deriv ψ lam + ((deriv Efun lam : ℝ) : ℂ) • ψ lam)) 0 =
      H0 ψ2 + (V ψ1 + V ψ1) -
        (((E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1) +
          ((E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0)) := by
  have h1 : HasDerivAt (fun lam : ℝ => H0 (deriv ψ lam)) (H0 ψ2) 0 :=
    hasDerivAt_linearMap_comp H0 hψ2
  have hVψ' : HasDerivAt (fun lam : ℝ => V (ψ lam)) (V ψ1) 0 :=
    hasDerivAt_linearMap_comp V hψ1
  have hVderiv : HasDerivAt (fun lam : ℝ => V (deriv ψ lam)) (V ψ2) 0 :=
    hasDerivAt_linearMap_comp V hψ2
  have hscalar : HasDerivAt (fun lam : ℝ => (lam : ℂ)) (1 : ℂ) 0 :=
    hasDerivAt_ofReal_id
  have hprod : HasDerivAt (fun lam : ℝ => (lam : ℂ) • V (deriv ψ lam))
      (V ψ1) 0 := by
    have h := hscalar.smul hVderiv
    have h' : HasDerivAt (fun lam : ℝ => (lam : ℂ) • V (deriv ψ lam))
        ((0 : ℂ) • V ψ2 + (1 : ℂ) • V (deriv ψ 0)) 0 := h
    simpa [hψderiv0] using h'
  have hsum1 : HasDerivAt
      (fun lam : ℝ => H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam)))
      (H0 ψ2 + (V ψ1 + V ψ1)) 0 := by
    have hsum := h1.add (hVψ'.add hprod)
    have hfun : (fun lam : ℝ =>
        H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam))) =
        (fun lam : ℝ => H0 (deriv ψ lam)) +
          ((fun lam : ℝ => V (ψ lam)) + (fun lam : ℝ => (lam : ℂ) • V (deriv ψ lam))) := rfl
    have hsum' : HasDerivAt
        ((fun lam : ℝ => H0 (deriv ψ lam)) +
          ((fun lam : ℝ => V (ψ lam)) + (fun lam : ℝ => (lam : ℂ) • V (deriv ψ lam))))
        (H0 ψ2 + (V ψ1 + V ψ1)) 0 := hsum
    rw [hfun]
    exact hsum'
  have hEcomp2 : HasDerivAt (fun lam : ℝ => ((deriv Efun lam : ℝ) : ℂ)) (E2 : ℂ) 0 :=
    hE2.ofReal_comp
  have hEscalar : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ)) (E1 : ℂ) 0 :=
    hE1.ofReal_comp
  have htermA : HasDerivAt (fun lam : ℝ => ((deriv Efun lam : ℝ) : ℂ) • ψ lam)
      ((E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0) 0 := by
    have h := hEcomp2.smul hψ1
    have h' : HasDerivAt (fun lam : ℝ => ((deriv Efun lam : ℝ) : ℂ) • ψ lam)
        (((deriv Efun 0 : ℝ) : ℂ) • ψ1 + (E2 : ℂ) • ψ 0) 0 := h
    simpa [hEderiv0, hψ0] using h'
  have htermB : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ) • deriv ψ lam)
      ((E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1) 0 := by
    have h := hEscalar.smul hψ2
    have h' : HasDerivAt (fun lam : ℝ => (Efun lam : ℂ) • deriv ψ lam)
        ((Efun 0 : ℂ) • ψ2 + (E1 : ℂ) • deriv ψ 0) 0 := h
    simpa [hE0, hψderiv0] using h'
  have hsum2 : HasDerivAt
      (fun lam : ℝ => (Efun lam : ℂ) • deriv ψ lam + ((deriv Efun lam : ℝ) : ℂ) • ψ lam)
      (((E0 : ℂ) • ψ2 + (E1 : ℂ) • ψ1) + ((E1 : ℂ) • ψ1 + (E2 : ℂ) • ψ0)) 0 := by
    have h := htermB.add htermA
    have hfun : (fun lam : ℝ =>
        (Efun lam : ℂ) • deriv ψ lam + ((deriv Efun lam : ℝ) : ℂ) • ψ lam) =
        (fun lam : ℝ => (Efun lam : ℂ) • deriv ψ lam) +
          (fun lam : ℝ => ((deriv Efun lam : ℝ) : ℂ) • ψ lam) := rfl
    rw [hfun]
    exact h
  have hG := hsum1.sub hsum2
  have hfunG : (fun lam : ℝ =>
      H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam)) -
        ((Efun lam : ℂ) • deriv ψ lam + ((deriv Efun lam : ℝ) : ℂ) • ψ lam)) =
      (fun lam : ℝ => H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam))) -
        (fun lam : ℝ => (Efun lam : ℂ) • deriv ψ lam + ((deriv Efun lam : ℝ) : ℂ) • ψ lam) := rfl
  rw [hfunG]
  exact hG.deriv

/-- **Second-order Rayleigh–Schrödinger equation along an analytic branch.**
    For an analytic eigenbranch, the first and second derivatives at `0`
    satisfy the first- and second-order perturbation recursion. -/
theorem second_order_equation_of_branch
    {H0 V : E →ₗ[ℂ] E} {Efun : ℝ → ℝ} {ψ : ℝ → E}
    (hbranch : IsEigenbranch H0 V Efun ψ)
    (hEan : AnalyticAt ℝ Efun 0) (hψan : AnalyticAt ℝ ψ 0) :
    (H0 (deriv ψ 0) + V (ψ 0) =
        (Efun 0 : ℂ) • deriv ψ 0 + ((deriv Efun 0 : ℝ) : ℂ) • ψ 0) ∧
    (H0 (deriv (deriv ψ) 0) + (2 : ℂ) • V (deriv ψ 0) =
        (Efun 0 : ℂ) • deriv (deriv ψ) 0 +
          ((2 * deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
          ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0) := by
  have hFzero : branchResidual H0 V Efun ψ = fun _ => 0 := by
    funext lam
    simp [branchResidual, hbranch lam]
  have hFderiv0 : deriv (branchResidual H0 V Efun ψ) 0 = 0 := by
    rw [hFzero]; simp
  have hFderiv2 : deriv (deriv (branchResidual H0 V Efun ψ)) 0 = 0 := by
    rw [hFzero]; simp
  -- first derivative equation
  have hE0diff : DifferentiableAt ℝ Efun 0 := hEan.differentiableAt
  have hψ0diff : DifferentiableAt ℝ ψ 0 := hψan.differentiableAt
  have hderivF0 : deriv (branchResidual H0 V Efun ψ) 0 =
      H0 (deriv ψ 0) + (V (ψ 0) + (0 : ℂ) • V (deriv ψ 0)) -
        ((Efun 0 : ℂ) • deriv ψ 0 + ((deriv Efun 0 : ℝ) : ℂ) • ψ 0) :=
    deriv_branchResidual_eq H0 V Efun ψ hE0diff hψ0diff
  have hEq1 : H0 (deriv ψ 0) + V (ψ 0) =
      (Efun 0 : ℂ) • deriv ψ 0 + ((deriv Efun 0 : ℝ) : ℂ) • ψ 0 := by
    rw [hderivF0] at hFderiv0
    simp only [zero_smul, add_zero] at hFderiv0
    -- hFderiv0 : lhs - rhs = 0
    exact sub_eq_zero.mp hFderiv0
  refine ⟨hEq1, ?_⟩
  -- eventually differentiable near 0
  have hEv : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ Efun x :=
    hEan.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  have hψv : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ x :=
    hψan.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  let G : ℝ → E := fun lam =>
    H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam)) -
      ((Efun lam : ℂ) • deriv ψ lam + ((deriv Efun lam : ℝ) : ℂ) • ψ lam)
  have hFG : deriv (branchResidual H0 V Efun ψ) =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [hEv, hψv] with x hEx hψx
    exact deriv_branchResidual_eq H0 V Efun ψ hEx hψx
  have hGderiv0 : deriv G 0 = 0 := by
    rw [← hFG.deriv_eq]
    exact hFderiv2
  -- derivatives at 0 from analyticity
  have hE1_deriv : HasDerivAt Efun (deriv Efun 0) 0 :=
    hEan.differentiableAt.hasDerivAt
  have hE2_deriv : HasDerivAt (deriv Efun) (deriv (deriv Efun) 0) 0 :=
    hEan.deriv.differentiableAt.hasDerivAt
  have hψ1_deriv : HasDerivAt ψ (deriv ψ 0) 0 :=
    hψan.differentiableAt.hasDerivAt
  have hψ2_deriv : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 :=
    hψan.deriv.differentiableAt.hasDerivAt
  have hGderiv_eval :
      deriv (fun lam : ℝ =>
        H0 (deriv ψ lam) + (V (ψ lam) + (lam : ℂ) • V (deriv ψ lam)) -
          ((Efun lam : ℂ) • deriv ψ lam +
            ((deriv Efun lam : ℝ) : ℂ) • ψ lam)) 0 =
      H0 (deriv (deriv ψ) 0) +
          (V (deriv ψ 0) + V (deriv ψ 0)) -
        (((Efun 0 : ℂ) • deriv (deriv ψ) 0 +
            ((deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0) +
          (((deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
            ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0)) := by
    have h := deriv_residualDerivFun_at_zero H0 V Efun ψ
      (E0 := Efun 0) (E1 := deriv Efun 0) (E2 := deriv (deriv Efun) 0)
      (ψ0 := ψ 0) (ψ1 := deriv ψ 0) (ψ2 := deriv (deriv ψ) 0)
      rfl hE1_deriv hE2_deriv rfl hψ1_deriv hψ2_deriv rfl rfl
    simpa using h
  have hG0 :
      H0 (deriv (deriv ψ) 0) +
          (V (deriv ψ 0) + V (deriv ψ 0)) -
        (((Efun 0 : ℂ) • deriv (deriv ψ) 0 +
            ((deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0) +
          (((deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
            ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0)) = 0 := by
    rw [← hGderiv_eval]
    exact hGderiv0
  have hEq2 :
      H0 (deriv (deriv ψ) 0) + (2 : ℂ) • V (deriv ψ 0) =
        (Efun 0 : ℂ) • deriv (deriv ψ) 0 +
          ((2 * deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
          ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0 := by
    have hEq := sub_eq_zero.mp hG0
    calc
      H0 (deriv (deriv ψ) 0) + (2 : ℂ) • V (deriv ψ 0) =
          H0 (deriv (deriv ψ) 0) +
            (V (deriv ψ 0) + V (deriv ψ 0)) := by module
      _ = ((Efun 0 : ℂ) • deriv (deriv ψ) 0 +
            ((deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0) +
          (((deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
            ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0) := hEq
      _ = (Efun 0 : ℂ) • deriv (deriv ψ) 0 +
          ((2 * deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
          ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0 := by
        push_cast
        module
  exact hEq2

end SecondOrderCalculus

end

end DPT

namespace DPT

noncomputable section

section OutsideBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Spectral basis outside `D`.**  The restriction of a symmetric `H0` to
    the orthogonal complement of `D = ker(H0 - E0)` is symmetric, hence has
    an orthonormal eigenbasis with real eigenvalues `E_m`.  Each `E_m` differs
    from `E0`, since `D` is the full `E0`-eigenspace. -/
lemma exists_outside_eigenbasis
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (E0 : ℝ) :
    ∃ (k : ℕ)
      (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
      (Eout : Fin k → ℝ),
      (∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E)) ∧
      (∀ m : Fin k, Eout m ≠ E0) := by
  let D := degEigenspace H0 E0
  have hInv : ∀ v ∈ Dᗮ, H0 v ∈ Dᗮ :=
    orthogonalComplement_degEigenspace_invariant hH0 E0
  let Hrest : Dᗮ →ₗ[ℂ] Dᗮ := H0.restrict hInv
  have hHrest : Hrest.IsSymmetric := hH0.restrict_invariant hInv
  let k := Module.finrank ℂ Dᗮ
  let b : OrthonormalBasis (Fin k) ℂ Dᗮ := hHrest.eigenvectorBasis rfl
  let Eout : Fin k → ℝ := hHrest.eigenvalues rfl
  refine ⟨k, b, Eout, ?_, ?_⟩
  · intro m
    have h := hHrest.apply_eigenvectorBasis rfl m
    have hcoe := congrArg (fun x : Dᗮ => (x : E)) h
    simpa [Hrest, D, LinearMap.restrict_apply, b, Eout] using hcoe
  · intro m hm
    have h := hHrest.apply_eigenvectorBasis rfl m
    have hcoe := congrArg (fun x : Dᗮ => (x : E)) h
    have hH0bm : H0 (b m : E) = (E0 : ℂ) • (b m : E) := by
      simpa [Hrest, D, LinearMap.restrict_apply, b, Eout, hm] using hcoe
    have hmemD : (b m : E) ∈ D := Module.End.mem_eigenspace_iff.mpr hH0bm
    have hmemOrth : (b m : E) ∈ Dᗮ := (b m).prop
    have hinner : inner ℂ (b m : E) (b m : E) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmemD hmemOrth
    have hzero : (b m : E) = 0 := inner_self_eq_zero.mp hinner
    have hsub : (b m : Dᗮ) = 0 := Subtype.ext hzero
    exact (b.toBasis.ne_zero m) hsub

/-- Quantitative gap bound for an outside eigenbasis: every outside
    eigenvalue `E_m` is separated from `E0` by at least the positive gap
    `δ` supplied by `HasPositiveOutsideGap`. -/
lemma outside_eigenvalue_gap
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) {E0 : ℝ}
    (hgap : HasPositiveOutsideGap H0 E0)
    {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
    (Eout : Fin k → ℝ)
    (heigen : ∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E))
    (m : Fin k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ |Eout m - E0| := by
  rcases hgap with ⟨δ, hδpos, hδ⟩
  refine ⟨δ, hδpos, ?_⟩
  have hmem : (b m : E) ∈ Module.End.eigenspace H0 (Eout m : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (heigen m)
  have hne : (b m : E) ≠ 0 := by
    intro hzero
    exact (b.toBasis.ne_zero m) (Subtype.ext hzero)
  have heig : Module.End.HasEigenvalue H0 (Eout m : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hne⟩
  have hEout_ne : Eout m ≠ E0 := by
    intro hm
    have hmem0 : (b m : E) ∈ degEigenspace H0 E0 := by
      apply Module.End.mem_eigenspace_iff.mpr
      simpa [hm] using heigen m
    have hmemOrth : (b m : E) ∈ (degEigenspace H0 E0)ᗮ := (b m).prop
    have hinner : inner ℂ (b m : E) (b m : E) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem0 hmemOrth
    have hzeroE : (b m : E) = 0 := inner_self_eq_zero.mp hinner
    exact hne hzeroE
  have hcast_ne : (Eout m : ℂ) ≠ (E0 : ℂ) := by
    intro h
    exact hEout_ne (Complex.ofReal_injective h)
  have hbound := hδ (Eout m : ℂ) heig hcast_ne
  have hnorm : ‖(Eout m : ℂ) - (E0 : ℂ)‖ = |Eout m - E0| := by
    rw [show (Eout m : ℂ) - (E0 : ℂ) = ((Eout m - E0 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm] at hbound

/-- An outside eigenvalue is never equal to `E0`, so the perturbation
    denominators `E0 - E_m` are nonzero. -/
lemma outside_eigenvalue_sub_ne_zero
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (E0 : ℝ)
    {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
    (Eout : Fin k → ℝ)
    (heigen : ∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E))
    (m : Fin k) : E0 - Eout m ≠ 0 := by
  intro hzero
  have hm : Eout m = E0 := (sub_eq_zero.mp hzero).symm
  have hmem : (b m : E) ∈ Module.End.eigenspace H0 (E0 : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    simpa [hm] using heigen m
  have hmemOrth : (b m : E) ∈ (degEigenspace H0 E0)ᗮ := (b m).prop
  have hinner : inner ℂ (b m : E) (b m : E) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem hmemOrth
  have hzeroE : (b m : E) = 0 := inner_self_eq_zero.mp hinner
  exact (b.toBasis.ne_zero m) (Subtype.ext hzeroE)

end OutsideBasis

end

end DPT

namespace DPT

noncomputable section

section SecondOrderAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Inner product of a good basis vector with `V` acting on another good
    basis vector. -/
lemma inner_goodState_V_goodState
    {D : Submodule ℂ E} [D.HasOrthogonalProjection] {V : E →ₗ[ℂ] E}
    {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ D} {v : Fin n → ℝ}
    (hgood : IsGoodStateBasis D V g v) (a c : Fin n) :
    inner ℂ (g a : E) (V (g c : E)) =
      (v c : ℂ) * inner ℂ (g a : E) (g c : E) := by
  have hcomp : compressedOperator D V (g c : E) = (v c : ℂ) • (g c : E) :=
    goodEq_of_isGoodStateBasis hgood c
  have hP : D.starProjection (V (g c : E)) = (v c : ℂ) • (g c : E) := by
    rw [compressedOperator_apply_of_mem V (g c).prop] at hcomp
    exact hcomp
  calc
    inner ℂ (g a : E) (V (g c : E))
        = inner ℂ (g a : E) (D.starProjection (V (g c : E))) :=
          (inner_eq_starProjection (g a : E) (V (g c : E)) (g a).prop).symm
    _ = inner ℂ (g a : E) ((v c : ℂ) • (g c : E)) := by rw [hP]
    _ = (v c : ℂ) * inner ℂ (g a : E) (g c : E) := by rw [inner_smul_right]

/-- Inner products of vectors of an orthonormal basis of `D` in the ambient
    space `E`. -/
lemma inner_good_eq_ite
    {D : Submodule ℂ E} {n : ℕ} (g : OrthonormalBasis (Fin n) ℂ D) (a c : Fin n) :
    inner ℂ (g a : E) (g c : E) = if a = c then (1 : ℂ) else 0 := by
  simpa using g.inner_eq_ite a c

/-- A vector in `Dᗮ` expands in an orthonormal eigenbasis `b` of `Dᗮ`. -/
lemma outside_sum_repr_coe
    {D : Submodule ℂ E} {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℂ Dᗮ) {x : E} (hx : x ∈ Dᗮ) :
    (∑ m : Fin k, inner ℂ ((b m : Dᗮ) : E) x • ((b m : Dᗮ) : E)) = x := by
  have h := b.sum_repr' (⟨x, hx⟩ : Dᗮ)
  have hcoe := congrArg (fun y : Dᗮ => (y : E)) h
  simpa using hcoe

/-- Every good-state vector is orthogonal to every vector of the outside
    orthonormal basis. -/
lemma inner_good_outside_eq_zero
    {D : Submodule ℂ E} {n k : ℕ} (g : OrthonormalBasis (Fin n) ℂ D)
    (b : OrthonormalBasis (Fin k) ℂ Dᗮ) (a : Fin n) (m : Fin k) :
    inner ℂ (g a : E) ((b m : Dᗮ) : E) = 0 := by
  exact Submodule.inner_right_of_mem_orthogonal (g a).prop (b m).prop

lemma inner_outside_good_eq_zero
    {D : Submodule ℂ E} {n k : ℕ} (g : OrthonormalBasis (Fin n) ℂ D)
    (b : OrthonormalBasis (Fin k) ℂ Dᗮ) (a : Fin n) (m : Fin k) :
    inner ℂ ((b m : Dᗮ) : E) (g a : E) = 0 := by
  exact Submodule.inner_left_of_mem_orthogonal (g a).prop (b m).prop

/-- Inner product pairing between an outside basis vector and an operator
    polynomial in `H0` and scalars, used to solve the first-order correction
    equation. -/
lemma inner_outside_H0_sub
    {H0 : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) {E0 : ℝ}
    {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
    (Eout : Fin k → ℝ)
    (heigen : ∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E))
    (m : Fin k) (q : E) :
    inner ℂ (b m : E) (H0 q - (E0 : ℂ) • q) =
      ((Eout m - E0 : ℝ) : ℂ) * inner ℂ (b m : E) q := by
  have hH0q : inner ℂ (b m : E) (H0 q) =
      inner ℂ (H0 (b m : E)) q := (hH0 (b m : E) q).symm
  calc
    inner ℂ (b m : E) (H0 q - (E0 : ℂ) • q)
        = inner ℂ (b m : E) (H0 q) -
            inner ℂ (b m : E) ((E0 : ℂ) • q) := by
          rw [inner_sub_right]
    _ = inner ℂ (H0 (b m : E)) q -
            (E0 : ℂ) * inner ℂ (b m : E) q := by
          rw [hH0q, inner_smul_right]
    _ = inner ℂ ((Eout m : ℂ) • (b m : E)) q -
            (E0 : ℂ) * inner ℂ (b m : E) q := by
          rw [heigen m]
    _ = ((Eout m : ℂ) - (E0 : ℂ)) * inner ℂ (b m : E) q := by
          rw [inner_smul_left]
          simp only [Complex.conj_ofReal]
          ring
    _ = ((Eout m - E0 : ℝ) : ℂ) * inner ℂ (b m : E) q := by
          push_cast
          ring

end SecondOrderAlgebra

end

end DPT

namespace DPT

noncomputable section

section SecondOrderAlgebra2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A good basis state `g a` pairs with `V z` for any `z ∈ D` as with its
    eigenvalue `v a`. -/
lemma inner_good_V_mem_D
    {D : Submodule ℂ E} [D.HasOrthogonalProjection] {V : E →ₗ[ℂ] E}
    (hV : V.IsSymmetric) {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ D}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis D V g v)
    (a : Fin n) {z : E} (hz : z ∈ D) :
    inner ℂ (g a : E) (V z) = (v a : ℂ) * inner ℂ (g a : E) z := by
  calc
    inner ℂ (g a : E) (V z) = inner ℂ (V (g a : E)) z := (hV (g a : E) z).symm
    _ = inner ℂ (D.starProjection (V (g a : E))) z :=
          (inner_starProjection_eq_self (V (g a : E)) z hz).symm
    _ = inner ℂ (compressedOperator D V (g a : E)) z := by
          rw [compressedOperator_apply_of_mem V (g a).prop]
    _ = inner ℂ ((v a : ℂ) • (g a : E)) z := by
          rw [goodEq_of_isGoodStateBasis hgood a]
    _ = (v a : ℂ) * inner ℂ (g a : E) z := by
          rw [inner_smul_left]
          simp only [Complex.conj_ofReal]

/-- Coefficients of the first-order correction vector `q = ψ1 - P ψ1` in an
    outside orthonormal eigenbasis. -/
lemma outside_coefficient_eq
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric)
    {E0 E1 : ℝ} {ψ0 ψ1 : E}
    {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis (degEigenspace H0 E0) V g v)
    (a : Fin n) (hψ0 : ψ0 = (g a : E))
    (h1 : H0 ψ1 + V ψ0 = (E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0)
    {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
    (Eout : Fin k → ℝ)
    (heigen : ∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E))
    (m : Fin k) (hE1 : E1 = v a) (hsub : E0 - Eout m ≠ 0) :
    inner ℂ (b m : E) (ψ1 - (degEigenspace H0 E0).starProjection ψ1) =
      inner ℂ (b m : E) (V (g a : E)) / ((E0 - Eout m : ℝ) : ℂ) := by
  let D := degEigenspace H0 E0
  change inner ℂ (b m : E) (ψ1 - D.starProjection ψ1) =
    inner ℂ (b m : E) (V (g a : E)) / ((E0 - Eout m : ℝ) : ℂ)
  -- first-order difference equation
  have hH0eq : H0 ψ1 - (E0 : ℂ) • ψ1 = (E1 : ℂ) • ψ0 - V ψ0 := by
    have h := h1
    -- rearrange
    calc
      H0 ψ1 - (E0 : ℂ) • ψ1
          = (H0 ψ1 + V ψ0) - ((E0 : ℂ) • ψ1 + V ψ0) := by module
      _ = ((E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0) - ((E0 : ℂ) • ψ1 + V ψ0) := by rw [h]
      _ = (E1 : ℂ) • ψ0 - V ψ0 := by module
  have hmem : D.starProjection ψ1 ∈ D := D.starProjection_apply_mem ψ1
  have hH0P : H0 (D.starProjection ψ1) = (E0 : ℂ) • D.starProjection ψ1 :=
    Module.End.mem_eigenspace_iff.mp hmem
  have hq_apply :
      H0 (ψ1 - D.starProjection ψ1) - (E0 : ℂ) • (ψ1 - D.starProjection ψ1) =
        H0 ψ1 - (E0 : ℂ) • ψ1 := by
    rw [map_sub, smul_sub, hH0P]
    module
  have hq_eq :
      H0 (ψ1 - D.starProjection ψ1) - (E0 : ℂ) • (ψ1 - D.starProjection ψ1) =
        -((V ψ0) - (E1 : ℂ) • ψ0) := by
    rw [hq_apply]
    calc
      H0 ψ1 - (E0 : ℂ) • ψ1 = (E1 : ℂ) • ψ0 - V ψ0 := hH0eq
      _ = -((V ψ0) - (E1 : ℂ) • ψ0) := by module
  -- pair with b m
  have hpair := congrArg (fun x : E => inner ℂ (b m : E) x) hq_eq
  have hL : inner ℂ (b m : E)
      (H0 (ψ1 - D.starProjection ψ1) - (E0 : ℂ) • (ψ1 - D.starProjection ψ1)) =
      ((Eout m - E0 : ℝ) : ℂ) *
        inner ℂ (b m : E) (ψ1 - D.starProjection ψ1) :=
    inner_outside_H0_sub hH0 b Eout heigen m (ψ1 - D.starProjection ψ1)
  have hR : inner ℂ (b m : E) (-((V ψ0) - (E1 : ℂ) • ψ0)) =
      -inner ℂ (b m : E) (V (g a : E)) := by
    rw [hψ0]
    have hinnerE1 : inner ℂ (b m : E) ((E1 : ℂ) • (g a : E)) = 0 := by
      rw [inner_smul_right, inner_outside_good_eq_zero g b a m, mul_zero]
    calc
      inner ℂ (b m : E) (-((V (g a : E)) - (E1 : ℂ) • (g a : E)))
          = -inner ℂ (b m : E) ((V (g a : E)) - (E1 : ℂ) • (g a : E)) := by
            rw [inner_neg_right]
      _ = -(inner ℂ (b m : E) (V (g a : E)) -
            inner ℂ (b m : E) ((E1 : ℂ) • (g a : E))) := by
            rw [inner_sub_right]
      _ = -inner ℂ (b m : E) (V (g a : E)) := by
            rw [hinnerE1, sub_zero]
  have hmul : ((Eout m - E0 : ℝ) : ℂ) *
      inner ℂ (b m : E) (ψ1 - D.starProjection ψ1) =
      - inner ℂ (b m : E) (V (g a : E)) := by
    rw [hL, hR] at hpair
    exact hpair
  -- solve for the coefficient
  have hd : ((E0 - Eout m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsub
  have hneg : ((Eout m - E0 : ℝ) : ℂ) = -((E0 - Eout m : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hneg, neg_mul] at hmul
  have hmul2 : ((E0 - Eout m : ℝ) : ℂ) *
      inner ℂ (b m : E) (ψ1 - D.starProjection ψ1) =
      inner ℂ (b m : E) (V (g a : E)) := neg_inj.mp hmul
  rw [eq_div_iff hd, mul_comm]
  exact hmul2

end SecondOrderAlgebra2

end

end DPT

namespace DPT

noncomputable section

section SecondOrderAlgebra3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The second-order energy coefficient (half the second derivative) equals
    the matrix element of `V` with the first-order outside correction
    `q = ψ1 - P ψ1`. -/
lemma second_derivative_eq_inner_correction
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (hV : V.IsSymmetric)
    {E0 E1 E2 : ℝ} {ψ0 ψ1 ψ2 : E}
    {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis (degEigenspace H0 E0) V g v)
    (a : Fin n) (hψ0 : ψ0 = (g a : E))
    (h2 : H0 ψ2 + (2 : ℂ) • V ψ1 =
        (E0 : ℂ) • ψ2 + ((2 * E1 : ℝ) : ℂ) • ψ1 + (E2 : ℂ) • ψ0)
    (hE1 : E1 = v a) :
    ((E2 / 2 : ℝ) : ℂ) =
      inner ℂ (g a : E) (V (ψ1 - (degEigenspace H0 E0).starProjection ψ1)) := by
  let D := degEigenspace H0 E0
  change ((E2 / 2 : ℝ) : ℂ) =
    inner ℂ (g a : E) (V (ψ1 - D.starProjection ψ1))
  let q : E := ψ1 - D.starProjection ψ1
  have hq_orth : q ∈ Dᗮ := D.sub_starProjection_mem_orthogonal ψ1
  have hgaD : (g a : E) ∈ D := (g a).prop
  have hH0ga : H0 (g a : E) = (E0 : ℂ) • (g a : E) :=
    Module.End.mem_eigenspace_iff.mp hgaD
  have hψ0D : ψ0 ∈ D := by simpa [hψ0] using hgaD
  -- pair the second-order equation with g_a
  have hpair := congrArg (fun x : E => inner ℂ (g a : E) x) h2
  have hL : inner ℂ (g a : E) (H0 ψ2 + (2 : ℂ) • V ψ1) =
      (E0 : ℂ) * inner ℂ (g a : E) ψ2 + (2 : ℂ) * inner ℂ (g a : E) (V ψ1) := by
    rw [inner_add_right, inner_smul_right]
    congr 1
    calc
      inner ℂ (g a : E) (H0 ψ2) = inner ℂ (H0 (g a : E)) ψ2 :=
        (hH0 (g a : E) ψ2).symm
      _ = inner ℂ ((E0 : ℂ) • (g a : E)) ψ2 := by rw [hH0ga]
      _ = (E0 : ℂ) * inner ℂ (g a : E) ψ2 := by
        rw [inner_smul_left]
        simp only [Complex.conj_ofReal]
  have hinnerψ0 : inner ℂ (g a : E) ψ0 = 1 := by
    rw [hψ0]
    simpa using (inner_good_eq_ite g a a)
  have hR : inner ℂ (g a : E)
      ((E0 : ℂ) • ψ2 + ((2 * E1 : ℝ) : ℂ) • ψ1 + (E2 : ℂ) • ψ0) =
      (E0 : ℂ) * inner ℂ (g a : E) ψ2 +
        ((2 * E1 : ℝ) : ℂ) * inner ℂ (g a : E) ψ1 + (E2 : ℂ) := by
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hinnerψ0, mul_one]
  rw [hL, hR] at hpair
  have hE2eq : (2 : ℂ) * inner ℂ (g a : E) (V ψ1) =
      ((2 * E1 : ℝ) : ℂ) * inner ℂ (g a : E) ψ1 + (E2 : ℂ) := by
    have hpair' := congrArg
      (fun z : ℂ => z - (E0 : ℂ) * inner ℂ (g a : E) ψ2) hpair
    calc
      2 * inner ℂ (g a : E) (V ψ1) =
          (E0 : ℂ) * inner ℂ (g a : E) ψ2 +
              2 * inner ℂ (g a : E) (V ψ1) -
            (E0 : ℂ) * inner ℂ (g a : E) ψ2 := by ring
      _ = ((E0 : ℂ) * inner ℂ (g a : E) ψ2 +
              ((2 * E1 : ℝ) : ℂ) * inner ℂ (g a : E) ψ1 + (E2 : ℂ)) -
            (E0 : ℂ) * inner ℂ (g a : E) ψ2 := hpair'
      _ = ((2 * E1 : ℝ) : ℂ) * inner ℂ (g a : E) ψ1 + (E2 : ℂ) := by ring
  -- isolate E2 / 2
  have hE2half : ((E2 / 2 : ℝ) : ℂ) =
      inner ℂ (g a : E) (V ψ1) - (E1 : ℂ) * inner ℂ (g a : E) ψ1 := by
    have h := hE2eq
    push_cast at h ⊢
    linear_combination (-1 / 2 : ℂ) * h
  -- decompose ψ1 into its D-part and outside correction
  have hψdecomp : ψ1 = D.starProjection ψ1 + q := by
    simp [q]
  have hPmem : D.starProjection ψ1 ∈ D := D.starProjection_apply_mem ψ1
  have hinnerV : inner ℂ (g a : E) (V ψ1) =
      (v a : ℂ) * inner ℂ (g a : E) (D.starProjection ψ1) +
        inner ℂ (g a : E) (V q) := by
    conv_lhs => rw [hψdecomp]
    rw [map_add, inner_add_right]
    congr 1
    exact inner_good_V_mem_D hV hgood a hPmem
  have hinnerψ1 : inner ℂ (g a : E) ψ1 =
      inner ℂ (g a : E) (D.starProjection ψ1) := by
    conv_lhs => rw [hψdecomp]
    rw [inner_add_right]
    have hgq : inner ℂ (g a : E) q = 0 :=
      Submodule.inner_right_of_mem_orthogonal hgaD hq_orth
    rw [hgq, add_zero]
  rw [hE2half, hinnerV, hinnerψ1, hE1]
  ring

end SecondOrderAlgebra3

end

end DPT

namespace DPT

noncomputable section

section SecondOrderAlgebra4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Expansion of the matrix element of `V` with the outside correction vector
    in an orthonormal outside eigenbasis yields the second-order energy sum. -/
lemma correction_inner_eq_secondOrder
    {H0 V : E →ₗ[ℂ] E} (hV : V.IsSymmetric) {E0 : ℝ} {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
    (Eout : Fin k → ℝ)
    {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)} (a : Fin n)
    {q : E} (hq_orth : q ∈ (degEigenspace H0 E0)ᗮ)
    (hcoeff : ∀ m : Fin k, inner ℂ (b m : E) q =
      inner ℂ (b m : E) (V (g a : E)) / ((E0 - Eout m : ℝ) : ℂ)) :
    inner ℂ (g a : E) (V q) =
      ((secondOrderEnergyCoefficient E0 Eout V (g a : E)
        (fun m : Fin k => (b m : E)) : ℝ) : ℂ) := by
  let z : Fin k → ℂ := fun m => inner ℂ (b m : E) (V (g a : E))
  let d : Fin k → ℝ := fun m => E0 - Eout m
  have hq_sum : (∑ m : Fin k, inner ℂ (b m : E) q • (b m : E)) = q :=
    outside_sum_repr_coe b hq_orth
  have hterm : ∀ m : Fin k,
      inner ℂ (g a : E) (V (inner ℂ (b m : E) q • (b m : E))) =
        ((‖z m‖ ^ 2 / d m : ℝ) : ℂ) := by
    intro m
    rw [map_smul, inner_smul_right]
    have hcoeff_m : inner ℂ (b m : E) q = z m / (d m : ℂ) := hcoeff m
    rw [hcoeff_m]
    have hconj : inner ℂ (g a : E) (V (b m : E)) = conj (z m) := by
      calc
        inner ℂ (g a : E) (V (b m : E)) = inner ℂ (V (g a : E)) (b m : E) :=
          (hV (g a : E) (b m : E)).symm
        _ = conj (inner ℂ (b m : E) (V (g a : E))) :=
          (inner_conj_symm (𝕜 := ℂ) (x := V (g a : E)) (y := (b m : E))).symm
    rw [hconj]
    have hz : z m * conj (z m) = ((‖z m‖ ^ 2 : ℝ) : ℂ) := by
      simpa using (Complex.mul_conj' (z m))
    calc
      (z m / (d m : ℂ)) * conj (z m)
          = (z m * conj (z m)) / (d m : ℂ) := by ring
      _ = ((‖z m‖ ^ 2 : ℝ) : ℂ) / (d m : ℂ) := by rw [hz]
      _ = ((‖z m‖ ^ 2 / d m : ℝ) : ℂ) := by push_cast; ring
  calc
    inner ℂ (g a : E) (V q)
        = inner ℂ (g a : E)
            (V (∑ m : Fin k, inner ℂ (b m : E) q • (b m : E))) := by rw [hq_sum]
    _ = inner ℂ (g a : E)
            (∑ m : Fin k, V (inner ℂ (b m : E) q • (b m : E))) := by
          rw [map_sum]
    _ = ∑ m : Fin k,
          inner ℂ (g a : E) (V (inner ℂ (b m : E) q • (b m : E))) := by
          rw [inner_sum]
    _ = ∑ m : Fin k, ((‖z m‖ ^ 2 / d m : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro m _
          exact hterm m
    _ = ((∑ m : Fin k, ‖z m‖ ^ 2 / d m : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
    _ = ((secondOrderEnergyCoefficient E0 Eout V (g a : E)
          (fun m : Fin k => (b m : E)) : ℝ) : ℂ) := rfl

end SecondOrderAlgebra4

end

end DPT

namespace DPT

noncomputable section

section SecondOrderAlgebra5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Algebraic second-order coefficient formula.**  Given first- and
    second-order perturbation equations with zeroth-order good state `g a`
    and an outside orthonormal eigenbasis, the second-order energy
    coefficient equals `∑_m |⟨m|V|g_a⟩|² / (E0 - E_m)`. -/
theorem second_order_algebra_from_jet
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (hV : V.IsSymmetric)
    {E0 E1 E2 : ℝ} {ψ0 ψ1 ψ2 : E}
    {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis (degEigenspace H0 E0) V g v)
    (a : Fin n) (hψ0 : ψ0 = (g a : E))
    (h1 : H0 ψ1 + V ψ0 = (E0 : ℂ) • ψ1 + (E1 : ℂ) • ψ0)
    (h2 : H0 ψ2 + (2 : ℂ) • V ψ1 =
        (E0 : ℂ) • ψ2 + ((2 * E1 : ℝ) : ℂ) • ψ1 + (E2 : ℂ) • ψ0)
    {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
    (Eout : Fin k → ℝ)
    (heigen : ∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E))
    (hsub : ∀ m : Fin k, E0 - Eout m ≠ 0) :
    E2 / 2 = secondOrderEnergyCoefficient E0 Eout V (g a : E)
      (fun m : Fin k => (b m : E)) := by
  let D := degEigenspace H0 E0
  change E2 / 2 = secondOrderEnergyCoefficient E0 Eout V (g a : E)
    (fun m : Fin k => (b m : E))
  -- derive E1 = v a from the first-order equation
  have hE1 : E1 = v a := by
    have hψ0D : ψ0 ∈ D := by rw [hψ0]; exact (g a).prop
    have hPψ0 : D.starProjection ψ0 = ψ0 := starProjection_eq_self_of_mem hψ0D
    have hP := congrArg (fun x : E => D.starProjection x) h1
    have hH0ψ1 : D.starProjection (H0 ψ1) = (E0 : ℂ) • D.starProjection ψ1 := by
      simpa [D] using starProjection_H0_apply hH0 E0 ψ1
    have hproj : D.starProjection (V ψ0) = (E1 : ℂ) • ψ0 := by
      have hP' : D.starProjection (H0 ψ1) + D.starProjection (V ψ0) =
          (E0 : ℂ) • D.starProjection ψ1 + (E1 : ℂ) • D.starProjection ψ0 := by
        simpa [map_add, map_smul] using hP
      rw [hH0ψ1, hPψ0] at hP'
      have := congrArg
        (fun x : E => x - (E0 : ℂ) • D.starProjection ψ1) hP'
      simpa using this
    have hgood_eq : D.starProjection (V ψ0) = (v a : ℂ) • ψ0 := by
      rw [hψ0]
      have hcomp := goodEq_of_isGoodStateBasis hgood a
      rw [compressedOperator_apply_of_mem V (g a).prop] at hcomp
      exact hcomp
    have hψ0ne : ψ0 ≠ 0 := by
      intro hzero
      rw [hψ0] at hzero
      have hsub0 : (g a : D) = 0 := Subtype.ext hzero
      exact (g.toBasis.ne_zero a) hsub0
    have hEq : (E1 : ℂ) • ψ0 = (v a : ℂ) • ψ0 := by
      rw [← hproj, hgood_eq]
    have hsub0 : ((E1 : ℂ) - (v a : ℂ)) • ψ0 = 0 := by
      rw [sub_smul, hEq, sub_self]
    have hscalar : (E1 : ℂ) - (v a : ℂ) = 0 :=
      (smul_eq_zero.mp hsub0).resolve_right hψ0ne
    exact Complex.ofReal_injective (sub_eq_zero.mp hscalar)
  -- solve for outside correction coefficients
  let q : E := ψ1 - D.starProjection ψ1
  have hq_orth : q ∈ Dᗮ := D.sub_starProjection_mem_orthogonal ψ1
  have hcoeff : ∀ m : Fin k, inner ℂ (b m : E) q =
      inner ℂ (b m : E) (V (g a : E)) / ((E0 - Eout m : ℝ) : ℂ) := by
    intro m
    exact outside_coefficient_eq hH0 hgood a hψ0 h1 b Eout heigen m hE1 (hsub m)
  have hE2half := second_derivative_eq_inner_correction hH0 hV hgood a hψ0 h2 hE1
  have hsum := correction_inner_eq_secondOrder hV b Eout a hq_orth hcoeff
  have hcomplex : ((E2 / 2 : ℝ) : ℂ) =
      ((secondOrderEnergyCoefficient E0 Eout V (g a : E)
        (fun m : Fin k => (b m : E)) : ℝ) : ℂ) := by
    rw [hE2half, hsum]
  exact Complex.ofReal_injective hcomplex

end SecondOrderAlgebra5

end

end DPT

namespace DPT

noncomputable section

section Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A good-state basis element is a good state. -/
lemma goodState_of_isGoodStateBasis
    {D : Submodule ℂ E} [D.HasOrthogonalProjection] {V : E →ₗ[ℂ] E}
    {n : ℕ} {g : OrthonormalBasis (Fin n) ℂ D} {v : Fin n → ℝ}
    (hgood : IsGoodStateBasis D V g v) (a : Fin n) :
    IsGoodState D V (v a) (g a : E) := by
  refine ⟨(g a).prop, ?_, ?_⟩
  · intro h0
    exact (g.toBasis.ne_zero a) (Subtype.ext h0)
  · exact goodEq_of_isGoodStateBasis hgood a

lemma analytic_coeff_zero {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt f p 0) : p.coeff 0 = f 0 := by
  unfold FormalMultilinearSeries.coeff
  exact hp.coeff_zero (fun _ : Fin 0 => (1 : ℝ))

lemma analytic_coeff_one {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt f p 0) : p.coeff 1 = deriv f 0 := by
  unfold FormalMultilinearSeries.coeff
  exact hp.deriv.symm

lemma analytic_coeff_two {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt f p 0) :
    p.coeff 2 = deriv (deriv f) 0 / 2 := by
  obtain ⟨r, hr⟩ := hp
  have h := hr.factorial_smul (y := (1 : ℝ)) 2
  have h' : (2 : ℝ) * p.coeff 2 = iteratedDeriv 2 f 0 := by
    rw [← iteratedDeriv_eq_iteratedFDeriv] at h
    change (Nat.factorial 2 • p.coeff 2) = iteratedDeriv 2 f 0 at h
    norm_num at h
    simpa [smul_eq_mul] using h
  have hd2 : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd2] at h'
  linarith

/-- First-order Taylor remainder estimate for a real analytic function. -/
lemma analytic_sub_linear_isBigO {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    (fun y : ℝ => f y - (f 0 + y * deriv f 0)) =O[𝓝 (0 : ℝ)] (fun y : ℝ => y ^ 2) := by
  obtain ⟨p, hp⟩ := hf
  have hO := hp.isBigO_sub_partialSum_pow 2
  have hsum : (fun y : ℝ => p.partialSum 2 y) = fun y => f 0 + y * deriv f 0 := by
    funext y
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    rw [analytic_coeff_zero hp, analytic_coeff_one hp]
    simp [pow_one]
  have hfun : (fun y : ℝ => f y - (f 0 + y * deriv f 0)) =
      fun y : ℝ => f (0 + y) - p.partialSum 2 y := by
    funext y
    have hy := congrFun hsum y
    rw [zero_add, hy]
  rw [hfun]
  simpa [Real.norm_eq_abs, abs_pow] using hO

/-- Second-order Taylor remainder estimate for a real analytic function. -/
lemma analytic_sub_quadratic_isBigO {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    (fun y : ℝ => f y - (f 0 + y * deriv f 0 + y ^ 2 * (deriv (deriv f) 0 / 2)))
      =O[𝓝 (0 : ℝ)] (fun y : ℝ => y ^ 3) := by
  obtain ⟨p, hp⟩ := hf
  have hO := hp.isBigO_sub_partialSum_pow 3
  have hc2 := analytic_coeff_two hp
  have hsum : (fun y : ℝ => p.partialSum 3 y) =
      fun y => f 0 + y * deriv f 0 + y ^ 2 * (deriv (deriv f) 0 / 2) := by
    funext y
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    rw [analytic_coeff_zero hp, analytic_coeff_one hp, hc2]
    norm_num
  have hfun : (fun y : ℝ =>
      f y - (f 0 + y * deriv f 0 + y ^ 2 * (deriv (deriv f) 0 / 2))) =
      fun y : ℝ => f (0 + y) - p.partialSum 3 y := by
    funext y
    have hy := congrFun hsum y
    rw [zero_add, hy]
  rw [hfun]
  refine hO.trans_le (fun y => ?_)
  simp [Real.norm_eq_abs]

/-! ### Main theorems -/

/-- **Projected diagonalization in a degenerate eigenspace.**  For `n > 1`,
    the compressed perturbation `P V P` on the degenerate eigenspace `D`
    has an orthonormal good-state basis with real first-order shifts. -/
theorem dpt_goodStateBasis
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (hV : V.IsSymmetric)
    (E0 : ℝ) {n : ℕ}
    (hn : Module.finrank ℂ (degEigenspace H0 E0) = n) (hn_deg : 1 < n) :
    ∃ (g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)) (v : Fin n → ℝ),
      IsGoodStateBasis (degEigenspace H0 E0) V g v ∧
      (∀ a : Fin n, IsGoodState (degEigenspace H0 E0) V (v a) (g a : E)) := by
  obtain ⟨g, v, hgood⟩ := exists_goodStateBasis hH0 hV E0 hn
  exact ⟨g, v, hgood, fun a => goodState_of_isGoodStateBasis hgood a⟩

/-- **First-order branch asymptotics.**  Along an analytic eigenbranch whose
    zeroth-order vector is a good state `g_a` with projected eigenvalue
    `v_a`, the first energy derivative is `v_a`, and
    `E_a(λ) = E0 + λ v_a + O(λ²)`. -/
theorem analytic_branch_first_order
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (hV : V.IsSymmetric)
    {E0 : ℝ} {n : ℕ}
    {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis (degEigenspace H0 E0) V g v)
    (hn : Module.finrank ℂ (degEigenspace H0 E0) = n) (hn_deg : 1 < n)
    (a : Fin n)
    {Efun : ℝ → ℝ} {ψ : ℝ → E}
    (hbranch : IsEigenbranch H0 V Efun ψ)
    (hEan : AnalyticAt ℝ Efun 0) (hψan : AnalyticAt ℝ ψ 0)
    (hE0 : Efun 0 = E0) (hψ0 : ψ 0 = (g a : E)) :
    deriv Efun 0 = v a ∧
    (fun lam : ℝ => Efun lam - (E0 + lam * v a)) =O[𝓝 (0 : ℝ)]
      (fun lam : ℝ => lam ^ 2) := by
  have hEderiv : HasDerivAt Efun (deriv Efun 0) 0 :=
    hEan.differentiableAt.hasDerivAt
  have hψderiv : HasDerivAt ψ (deriv ψ 0) 0 :=
    hψan.differentiableAt.hasDerivAt
  have hgoodstate : IsGoodState (degEigenspace H0 E0) V (v a) (ψ 0) := by
    rw [hψ0]
    exact goodState_of_isGoodStateBasis hgood a
  have hfirst : deriv Efun 0 = v a :=
    first_order_energy_eq_goodState hH0 hbranch hE0 hEderiv hψderiv hgoodstate
  refine ⟨hfirst, ?_⟩
  have hO := analytic_sub_linear_isBigO hEan
  simpa [hE0, hfirst] using hO

/-- **Second-order degenerate perturbation formula.**  Under the positive
    outside gap, if all first-order shifts `v_a` are distinct and an analytic
    eigenbranch starts at the good state `g_a`, then its second-order energy
    coefficient is `∑_m |⟨m|V|g_a⟩|² / (E0 - E_m)` for any orthonormal
    eigenbasis of `H0` outside `D`, together with the `O(λ³)` remainder and
    the quantitative gap bound. -/
theorem analytic_branch_second_order
    {H0 V : E →ₗ[ℂ] E} (hH0 : H0.IsSymmetric) (hV : V.IsSymmetric)
    {E0 : ℝ} (hgap : HasPositiveOutsideGap H0 E0)
    {n : ℕ}
    {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)}
    {v : Fin n → ℝ} (hgood : IsGoodStateBasis (degEigenspace H0 E0) V g v)
    (hn : Module.finrank ℂ (degEigenspace H0 E0) = n) (hn_deg : 1 < n)
    (a : Fin n) (hv_distinct : Function.Injective v)
    {Efun : ℝ → ℝ} {ψ : ℝ → E}
    (hbranch : IsEigenbranch H0 V Efun ψ)
    (hEan : AnalyticAt ℝ Efun 0) (hψan : AnalyticAt ℝ ψ 0)
    (hE0 : Efun 0 = E0) (hψ0 : ψ 0 = (g a : E)) :
    deriv Efun 0 = v a ∧
    ∃ (k : ℕ)
      (b : OrthonormalBasis (Fin k) ℂ (degEigenspace H0 E0)ᗮ)
      (Eout : Fin k → ℝ),
      (∀ m : Fin k, H0 (b m : E) = (Eout m : ℂ) • (b m : E)) ∧
      (∀ m : Fin k, E0 - Eout m ≠ 0) ∧
      (∀ m : Fin k, ∃ δ : ℝ, 0 < δ ∧ δ ≤ |Eout m - E0|) ∧
      deriv (deriv Efun) 0 / 2 =
        secondOrderEnergyCoefficient E0 Eout V (g a : E)
          (fun m : Fin k => (b m : E)) ∧
      (fun lam : ℝ => Efun lam -
          (E0 + lam * v a + lam ^ 2 *
            secondOrderEnergyCoefficient E0 Eout V (g a : E)
              (fun m : Fin k => (b m : E)))) =O[𝓝 (0 : ℝ)]
        (fun lam : ℝ => lam ^ 3) := by
  have hfirst := (analytic_branch_first_order hH0 hV hgood hn hn_deg a hbranch hEan hψan
    hE0 hψ0).1
  refine ⟨hfirst, ?_⟩
  obtain ⟨k, b, Eout, heigen, hne⟩ := exists_outside_eigenbasis hH0 E0
  obtain ⟨h1, h2⟩ := second_order_equation_of_branch hbranch hEan hψan
  have h1' : H0 (deriv ψ 0) + V (ψ 0) =
      (E0 : ℂ) • deriv ψ 0 + (v a : ℂ) • ψ 0 := by
    simpa [hE0, hfirst] using h1
  have h1'' : H0 (deriv ψ 0) + V (ψ 0) =
      (E0 : ℂ) • deriv ψ 0 + ((deriv Efun 0 : ℝ) : ℂ) • ψ 0 := by
    simpa [hE0] using h1
  have h2' : H0 (deriv (deriv ψ) 0) + (2 : ℂ) • V (deriv ψ 0) =
      (E0 : ℂ) • deriv (deriv ψ) 0 +
        ((2 * deriv Efun 0 : ℝ) : ℂ) • deriv ψ 0 +
        ((deriv (deriv Efun) 0 : ℝ) : ℂ) • ψ 0 := by
    simpa [hE0] using h2
  have hsub : ∀ m : Fin k, E0 - Eout m ≠ 0 :=
    fun m => outside_eigenvalue_sub_ne_zero hH0 E0 b Eout heigen m
  have hcoeff := second_order_algebra_from_jet hH0 hV hgood a hψ0
    (by simpa [hfirst] using h1'') h2' b Eout heigen hsub
  have hgap_bound : ∀ m : Fin k, ∃ δ : ℝ, 0 < δ ∧ δ ≤ |Eout m - E0| :=
    fun m => outside_eigenvalue_gap hH0 hgap b Eout heigen m
  have hO := analytic_sub_quadratic_isBigO hEan
  have hO' : (fun lam : ℝ => Efun lam -
      (E0 + lam * v a + lam ^ 2 *
        secondOrderEnergyCoefficient E0 Eout V (g a : E)
          (fun m : Fin k => (b m : E)))) =O[𝓝 (0 : ℝ)]
      (fun lam : ℝ => lam ^ 3) := by
    -- rewrite using derivatives and the coefficient formula
    have hrewrite : (fun lam : ℝ => Efun lam -
        (Efun 0 + lam * deriv Efun 0 + lam ^ 2 * (deriv (deriv Efun) 0 / 2))) =
        (fun lam : ℝ => Efun lam -
          (E0 + lam * v a + lam ^ 2 *
            secondOrderEnergyCoefficient E0 Eout V (g a : E)
              (fun m : Fin k => (b m : E)))) := by
      funext lam
      rw [hE0, hfirst, hcoeff]
    rw [← hrewrite]
    exact hO
  exact ⟨k, b, Eout, heigen, hsub, hgap_bound, hcoeff, hO'⟩

end Asymptotics

end

end DPT

namespace DPT

/-- If the projected eigenvalues `v a` are distinct, then the first-order
    energies `E0 + λ v a` are distinct for every nonzero `λ`; hence the
    degeneracy is fully lifted at first order. -/
theorem first_order_energies_injective
    {E0 lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} {v : Fin n → ℝ}
    (hv : Function.Injective v) :
    Function.Injective (fun a : Fin n => E0 + lam * v a) := by
  intro a b h
  apply hv
  have hmul : lam * v a = lam * v b := by
    have h' := congrArg (fun x : ℝ => x - E0) h
    simpa using h'
  exact mul_left_cancel₀ hlam hmul

end DPT


namespace DPT

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- An analytic eigenbranch with zeroth-order state `g_a` converges to `g_a`
    as `λ → 0`. -/
lemma analytic_branch_continuous_goodState
    {H0 : E →ₗ[ℂ] E} {E0 : ℝ} {n : ℕ}
    {g : OrthonormalBasis (Fin n) ℂ (degEigenspace H0 E0)}
    (a : Fin n) {Efun : ℝ → ℝ} {ψ : ℝ → E}
    (hψan : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = (g a : E)) :
    Tendsto ψ (𝓝 (0 : ℝ)) (𝓝 (g a : E)) := by
  have hcont : ContinuousAt ψ 0 := hψan.continuousAt
  simpa [hψ0] using hcont.tendsto

end

end DPT
