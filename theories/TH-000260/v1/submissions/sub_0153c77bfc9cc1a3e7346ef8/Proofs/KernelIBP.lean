import Definitions
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Kernel-level integration by parts for the first-argument Laplacian kinetic functional

This module proves the non-definitional integration-by-parts identity underlying the
Theory Card's kinetic energy formula: for a sufficiently smooth kernel `K` with integrable
first derivatives on the diagonal and integrable Laplacian and mixed-derivative summands,
the integral of `[Δ_{r₁} K(r₁, r₁')]_{r₁' = r₁}` is minus the integral of the mixed-gradient
trace, so `T = -1/2 ∫ [Δ₁ K]_{diag}` equals `+1/2 ∫ mixedTrace K`.

本模块证明理论卡动能公式背后的实质分部积分恒等式（非定义展开）：在对第一宗量的偏导、
混合二阶导数及对角导数满足光滑性和无穷远可积（边界项消失）的条件下，
`∫ [Δ_{r₁} K(r₁, r₁')]_{r₁' = r₁} dr₁ = -∫ mixedTrace K dr₁`，从而卡片动能
`T = -1/2 ∫ [Δ₁ K]_{diag}` 等于 `+1/2 ∫ mixedTrace K`（Dirichlet 形式）。
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate Topology

noncomputable section

namespace TRDM

section DerivLemmas

lemma hasFDerivAt_eval_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → (W →L[ℝ] ℂ)} {Lg : V →L[ℝ] (W →L[ℝ] ℂ)} {x : V} (hg : HasFDerivAt g Lg x) (v : W) :
    HasFDerivAt (fun u => g u v) ((ContinuousLinearMap.apply ℝ ℂ v).comp Lg) x :=
  (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hg

lemma fderiv_eval_apply_eq {f : Spatial → ℂ} {x v w : Spatial}
    (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    fderiv ℝ (fun u => fderiv ℝ f u v) x w = (fderiv ℝ (fderiv ℝ f) x w) v := by
  have h1 := (hasFDerivAt_eval_apply h.hasFDerivAt v).fderiv
  exact congrArg (fun L : Spatial →L[ℝ] ℂ => L w) h1

lemma partialDeriv1_eq_uncurried {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K)) (v x y : Spatial) :
    partialDeriv1 K v x y = fderiv ℝ (Function.uncurry K) (x, y) (v, 0) := by
  have hα : HasFDerivAt (fun u : Spatial => (u, y))
      ((ContinuousLinearMap.id ℝ Spatial).prod (0 : Spatial →L[ℝ] Spatial)) x := by
    simpa using (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hcomp := ((hK (x, y)).hasFDerivAt).comp x hα
  rw [partialDeriv1]
  rw [show (fun u => K u y) = Function.uncurry K ∘ (fun u : Spatial => (u, y)) from rfl,
    hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]

lemma hasFDerivAt_partialDeriv1_along_path {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K)))
    {α : Spatial → Spatial × Spatial} {L : Spatial →L[ℝ] (Spatial × Spatial)} {x : Spatial}
    (hα : HasFDerivAt α L x) (v : Spatial) :
    HasFDerivAt (fun t => partialDeriv1 K v (α t).1 (α t).2)
      ((ContinuousLinearMap.apply ℝ ℂ (v, (0 : Spatial))).comp
        (((fderiv ℝ (fderiv ℝ (Function.uncurry K))) (α x)).comp L)) x := by
  have heq : (fun t => partialDeriv1 K v (α t).1 (α t).2) =
      fun t => (fderiv ℝ (Function.uncurry K)) (α t) (v, 0) := by
    funext t
    exact partialDeriv1_eq_uncurried hK v (α t).1 (α t).2
  rw [heq]
  have hg : HasFDerivAt (fun t : Spatial => fderiv ℝ (Function.uncurry K) (α t))
      (((fderiv ℝ (fderiv ℝ (Function.uncurry K))) (α x)).comp L) x :=
    (hF (α x)).hasFDerivAt.comp x hα
  exact hasFDerivAt_eval_apply hg (v, 0)

lemma fderiv_partialDeriv1_along_path {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K)))
    {α : Spatial → Spatial × Spatial} {L : Spatial →L[ℝ] (Spatial × Spatial)} {x : Spatial}
    (hα : HasFDerivAt α L x) (v w : Spatial) :
    fderiv ℝ (fun t => partialDeriv1 K v (α t).1 (α t).2) x w =
      (fderiv ℝ (fderiv ℝ (Function.uncurry K)) (α x) (L w)) (v, 0) := by
  rw [(hasFDerivAt_partialDeriv1_along_path hK hF hα v).fderiv]
  simp [ContinuousLinearMap.comp_apply]

lemma partialDeriv1_fderiv_first {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K))) (x y v w : Spatial) :
    fderiv ℝ (fun t => partialDeriv1 K v t y) x w =
      (fderiv ℝ (fderiv ℝ (Function.uncurry K)) (x, y) (w, 0)) (v, 0) := by
  have hα : HasFDerivAt (fun t : Spatial => (t, y))
      ((ContinuousLinearMap.id ℝ Spatial).prod (0 : Spatial →L[ℝ] Spatial)) x := by
    simpa using (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  simpa [ContinuousLinearMap.prod_apply] using fderiv_partialDeriv1_along_path hK hF hα v w

lemma partialDeriv1_fderiv_second {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K))) (x y v w : Spatial) :
    fderiv ℝ (fun t => partialDeriv1 K v x t) y w =
      (fderiv ℝ (fderiv ℝ (Function.uncurry K)) (x, y) ((0 : Spatial), w)) (v, 0) := by
  have hα : HasFDerivAt (fun t : Spatial => (x, t))
      ((0 : Spatial →L[ℝ] Spatial).prod (ContinuousLinearMap.id ℝ Spatial)) y := by
    simpa using (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  simpa [ContinuousLinearMap.prod_apply] using fderiv_partialDeriv1_along_path hK hF hα v w

lemma partialDeriv1_fderiv_diag {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K))) (x v w : Spatial) :
    fderiv ℝ (fun t => partialDeriv1 K v t t) x w =
      (fderiv ℝ (fderiv ℝ (Function.uncurry K)) (x, x) (w, w)) (v, 0) := by
  have hα : HasFDerivAt (fun t : Spatial => (t, t))
      ((ContinuousLinearMap.id ℝ Spatial).prod (ContinuousLinearMap.id ℝ Spatial)) x := by
    simpa using (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  simpa [ContinuousLinearMap.prod_apply] using fderiv_partialDeriv1_along_path hK hF hα v w

lemma differentiable_partialDeriv1_diag {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K))) (v : Spatial) :
    Differentiable ℝ (fun t => partialDeriv1 K v t t) := by
  intro x
  have hα : HasFDerivAt (fun t : Spatial => (t, t))
      ((ContinuousLinearMap.id ℝ Spatial).prod (ContinuousLinearMap.id ℝ Spatial)) x := by
    simpa using (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  exact (hasFDerivAt_partialDeriv1_along_path hK hF hα v).differentiableAt

lemma slice_laplacian_summand_eq {K : Spatial → Spatial → ℂ}
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K))) (x v : Spatial) :
    (fderiv ℝ (fderiv ℝ (fun u => K u x)) x v) v =
      (fderiv ℝ (fderiv ℝ (Function.uncurry K)) (x, x) (v, 0)) (v, 0) := by
  have hslice_fderiv_diff : Differentiable ℝ (fderiv ℝ (fun u => K u x)) := by
    have heq : fderiv ℝ (fun u => K u x) = fun u =>
        (fderiv ℝ (Function.uncurry K) (u, x)).comp
          ((ContinuousLinearMap.id ℝ Spatial).prod (0 : Spatial →L[ℝ] Spatial)) := by
      funext u
      have hα : HasFDerivAt (fun u : Spatial => (u, x))
          ((ContinuousLinearMap.id ℝ Spatial).prod (0 : Spatial →L[ℝ] Spatial)) u := by
        simpa using (hasFDerivAt_id u).prodMk (hasFDerivAt_const x u)
      exact (((hK (u, x)).hasFDerivAt).comp u hα).fderiv
    rw [heq]
    intro u
    fun_prop
  have h1 := fderiv_eval_apply_eq (f := fun u => K u x) (x := x) (v := v) (w := v)
    (hslice_fderiv_diff x)
  have h2 := partialDeriv1_fderiv_first hK hF x x v v
  exact h1.symm.trans h2

lemma differentiable_of_contDiff_two {f : Spatial × Spatial → ℂ}
    (h : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  h.differentiable (by norm_num)

lemma differentiable_fderiv_of_contDiff_two {f : Spatial × Spatial → ℂ}
    (h : ContDiff ℝ 2 f) : Differentiable ℝ (fderiv ℝ f) :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

end DerivLemmas

section IntegralIBP

lemma integral_fderiv_along_eq_zero {h : Spatial → ℂ} (hh : Differentiable ℝ h) (v : Spatial)
    (hInt_h : Integrable h (volume : Measure Spatial))
    (hInt_h' : Integrable (fun x => fderiv ℝ h x v) (volume : Measure Spatial)) :
    ∫ x, fderiv ℝ h x v ∂(volume : Measure Spatial) = 0 := by
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Spatial)) (f := h) (g := fun _ : Spatial => (1 : ℂ)) (v := v)
    (by simpa using hInt_h')
    (by simp)
    (by simpa using hInt_h)
    (fun x _ => hh x)
    (fun x _ => differentiableAt_const _)
  simpa using H

/-- Kernel-level integration by parts: `∫ [Δ₁ K]_{diag} dr = -∫ mixedTrace K dr`.
The integrability assumptions are the precise whole-space boundary-vanishing (decay) conditions
referred to by the card; no boundary integral is present after applying the whole-space IBP theorem. -/
theorem integral_laplacianFirstDiag_eq_neg_mixedTrace
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Spatial) (K : Spatial → Spatial → ℂ)
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K)))
    (hInt_diag1 : ∀ i, Integrable (fun x => partialDeriv1 K (b i) x x) (volume : Measure Spatial))
    (hInt_lap : ∀ i, Integrable
      (fun x => (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i)) (volume : Measure Spatial))
    (hInt_mix : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i)) (volume : Measure Spatial)) :
    (∫ x, laplacianFirstDiag K x ∂(volume : Measure Spatial)) =
      -∫ x, mixedTrace b K x ∂(volume : Measure Spatial) := by
  have hpt : ∀ (i : ι) (x : Spatial),
      fderiv ℝ (fun t => partialDeriv1 K (b i) t t) x (b i) =
        (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i)
          + fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i) := by
    intro i x
    rw [partialDeriv1_fderiv_diag hK hF, slice_laplacian_summand_eq hK hF,
      partialDeriv1_fderiv_second hK hF]
    have hpair : (b i, b i) = (b i, (0 : Spatial)) + ((0 : Spatial), b i) := by simp
    rw [hpair, map_add, add_apply]
  have hInt_h' : ∀ i, Integrable (fun x => fderiv ℝ (fun t => partialDeriv1 K (b i) t t) x (b i))
      (volume : Measure Spatial) := by
    intro i
    have heq : (fun x => fderiv ℝ (fun t => partialDeriv1 K (b i) t t) x (b i)) =
        (fun x => (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i)
          + fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i)) := funext (hpt i)
    rw [heq]
    exact (hInt_lap i).add (hInt_mix i)
  have hzero : ∀ i, (∫ x, (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i)
      ∂(volume : Measure Spatial)) =
      -(∫ x, fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i) ∂(volume : Measure Spatial)) := by
    intro i
    have H := integral_fderiv_along_eq_zero (differentiable_partialDeriv1_diag hK hF (b i)) (b i)
      (hInt_diag1 i) (hInt_h' i)
    have heq : ∫ x, fderiv ℝ (fun t => partialDeriv1 K (b i) t t) x (b i) ∂(volume : Measure Spatial) =
        (∫ x, (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i) ∂(volume : Measure Spatial))
          + ∫ x, fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i) ∂(volume : Measure Spatial) := by
      rw [← integral_add (hInt_lap i) (hInt_mix i)]
      exact integral_congr_ae (Filter.Eventually.of_forall (hpt i))
    rw [heq] at H
    exact eq_neg_of_add_eq_zero_left H
  have hlap_sum : ∀ x, laplacianFirstDiag K x =
      ∑ i, (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i) := by
    intro x
    rw [laplacianFirstDiag, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply]
    simp
  calc (∫ x, laplacianFirstDiag K x ∂(volume : Measure Spatial))
      = ∑ i, ∫ x, (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i)
          ∂(volume : Measure Spatial) := by
        rw [← integral_finsetSum _ (fun i _ => hInt_lap i)]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun x => hlap_sum x))
    _ = ∑ i, -(∫ x, fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i)
          ∂(volume : Measure Spatial)) := by
        exact Finset.sum_congr rfl (fun i _ => hzero i)
    _ = -(∑ i, ∫ x, fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i)
          ∂(volume : Measure Spatial)) := by
        rw [Finset.sum_neg_distrib]
    _ = -(∫ x, mixedTrace b K x ∂(volume : Measure Spatial)) := by
        rw [← integral_finsetSum _ (fun i _ => hInt_mix i)]
        rfl

/-- **Primary kinetic integration-by-parts identity on kernels**: the Theory Card Laplacian
kinetic energy functional `-1/2 ∫ [Δ₁ K]_{diag} dr` equals the Dirichlet mixed-gradient trace
functional `+1/2 ∫ mixedTrace K dr`. Non-definitional: proved via whole-space integration by parts
along every orthonormal basis direction with vanishing boundary flux. -/
theorem kineticEnergyFromRDM_eq_dirichletEnergyFromRDM
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Spatial) (K : Spatial → Spatial → ℂ)
    (hK : Differentiable ℝ (Function.uncurry K))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry K)))
    (hInt_diag1 : ∀ i, Integrable (fun x => partialDeriv1 K (b i) x x) (volume : Measure Spatial))
    (hInt_lap : ∀ i, Integrable
      (fun x => (fderiv ℝ (fderiv ℝ (fun u => K u x)) x (b i)) (b i)) (volume : Measure Spatial))
    (hInt_mix : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => partialDeriv1 K (b i) x y) x (b i)) (volume : Measure Spatial)) :
    kineticEnergyFromRDM K = dirichletEnergyFromRDM b K := by
  rw [kineticEnergyFromRDM, dirichletEnergyFromRDM,
    integral_laplacianFirstDiag_eq_neg_mixedTrace b K hK hF hInt_diag1 hInt_lap hInt_mix]
  ring

end IntegralIBP

end TRDM
