import Proofs.Wavefunction
import Mathlib.Analysis.Complex.Basic

/-!
# Occupation-weighted orbital-mixture 1-RDM kernels: reality and non-negativity of T

For a 1-RDM kernel of the form `γ₁(r, r') = ∑_k w_k φ_k(r) conj(φ_k(r'))` with real occupation
weights `w_k ≥ 0` (natural-orbital decomposition of an ensemble / pure-state 1-RDM, or a
Hartree–Fock determinant where `w_k ∈ {0, 1}`), the diagonal mixed-gradient trace `mixedTrace`
is pointwise a non-negative real number cast to `ℂ`:
`mixedTrace γ₁(r) = ∑_k w_k ∑_i |∂_{b_i} φ_k(r)|²` (cast to `ℂ`).

Combining this with the kernel integration-by-parts theorem shows that the card's kinetic
energy `T = -1/2 ∫ [Δ₁ γ₁]_{diag}` is a real, non-negative number. This is a substantive
physical property of the 1-RDM kinetic functional, proved by complex partial differentiation
of finite orbital sums and whole-space integration by parts.
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate Topology

noncomputable section

namespace TRDM

section OrbitalMixture

lemma fderiv_ofReal_cast_apply {f : Spatial → ℝ} {x : Spatial}
    (hf : DifferentiableAt ℝ f x) (v : Spatial) :
    fderiv ℝ (fun u => (f u : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  have hc := (Complex.ofRealCLM.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hc
  have h1 := congrArg (fun L : Spatial →L[ℝ] ℂ => L v) hc.fderiv
  simpa [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using h1

lemma hasFDerivAt_conj_apply {f : Spatial → ℂ} {x : Spatial}
    (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun u => conj (f u))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => by simp))

lemma fderiv_conj_apply {f : Spatial → ℂ} {x : Spatial}
    (hf : DifferentiableAt ℝ f x) (v : Spatial) :
    fderiv ℝ (fun u => conj (f u)) x v = conj (fderiv ℝ f x v) := by
  have h1 := congrArg (fun L : Spatial →L[ℝ] ℂ => L v) (hasFDerivAt_conj_apply hf).fderiv
  simpa [ContinuousLinearMap.comp_apply] using h1

/-- First partial derivative of an occupation-weighted orbital mixture kernel:
`partialDeriv1 K v x y = ∑_k (w_k φ_k derivative in x along v) conj(φ_k y)`. -/
theorem partialDeriv1_orbitalMixture {κ : Type*} [Fintype κ] (w : κ → ℝ) (φ : κ → Spatial → ℂ)
    (hφ : ∀ k, Differentiable ℝ (φ k)) (v x y : Spatial) :
    partialDeriv1 (orbitalMixtureKernel w φ) v x y =
      ∑ k, ((w k : ℂ) * fderiv ℝ (φ k) x v) * conj (φ k y) := by
  have hfun : (fun u => orbitalMixtureKernel w φ u y) =
      (fun u => ∑ k, ((w k : ℂ) * conj (φ k y)) * φ k u) := by
    funext u
    unfold orbitalMixtureKernel
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsum : HasFDerivAt (fun u => ∑ k, ((w k : ℂ) * conj (φ k y)) * φ k u)
      (∑ k, ((w k : ℂ) * conj (φ k y)) • fderiv ℝ (φ k) x) x :=
    HasFDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (hφ k x).hasFDerivAt.const_mul ((w k : ℂ) * conj (φ k y)))
  rw [partialDeriv1, hfun, hsum.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Pointwise evaluation of the mixed-derivative trace of an orbital mixture kernel:
it is the complex cast of `∑_k w_k ∑_i |∂_{b_i} φ_k(r)|²` (via `Complex.normSq`). -/
theorem mixedTrace_orbitalMixture_eq {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (w : κ → ℝ) (φ : κ → Spatial → ℂ)
    (hφ : ∀ k, Differentiable ℝ (φ k)) (r : Spatial) :
    mixedTrace b (orbitalMixtureKernel w φ) r =
      ((∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i))) : ℝ) : ℂ) := by
  have hfun : ∀ i, (fun y => partialDeriv1 (orbitalMixtureKernel w φ) (b i) r y) =
      (fun y => ∑ k, ((w k : ℂ) * fderiv ℝ (φ k) r (b i)) * conj (φ k y)) := by
    intro i
    funext y
    exact partialDeriv1_orbitalMixture w φ hφ (b i) r y
  have hinner : ∀ i : ι, fderiv ℝ (fun y => partialDeriv1 (orbitalMixtureKernel w φ) (b i) r y)
      r (b i) = ∑ k, ((w k * Complex.normSq (fderiv ℝ (φ k) r (b i)) : ℝ) : ℂ) := by
    intro i
    rw [hfun i]
    have hsum : HasFDerivAt (fun y => ∑ k, ((w k : ℂ) * fderiv ℝ (φ k) r (b i)) * conj (φ k y))
        (∑ k, ((w k : ℂ) * fderiv ℝ (φ k) r (b i)) •
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (φ k) r))) r :=
      HasFDerivAt.fun_sum (u := Finset.univ)
        (fun k _ => (hasFDerivAt_conj_apply (hφ k r)).const_mul
          ((w k : ℂ) * fderiv ℝ (φ k) r (b i)))
    rw [hsum.fderiv]
    have hval : (∑ k, ((w k : ℂ) * fderiv ℝ (φ k) r (b i)) •
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (φ k) r))) (b i)
        = ∑ k, ((w k * Complex.normSq (fderiv ℝ (φ k) r (b i)) : ℝ) : ℂ) := by
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      change ((w k : ℂ) * fderiv ℝ (φ k) r (b i)) * conj (fderiv ℝ (φ k) r (b i)) =
        ((w k * Complex.normSq (fderiv ℝ (φ k) r (b i)) : ℝ) : ℂ)
      rw [show ((w k : ℂ) * fderiv ℝ (φ k) r (b i)) * conj (fderiv ℝ (φ k) r (b i)) =
          (w k : ℂ) * (fderiv ℝ (φ k) r (b i) * conj (fderiv ℝ (φ k) r (b i))) by ring,
        Complex.mul_conj]
      push_cast
      ring
    exact hval
  rw [mixedTrace]
  simp_rw [hinner]
  push_cast
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Non-negative Dirichlet integrand (real-valued) associated with an occupation-weighted
orbital mixture: `M(r) = ∑_k w_k ∑_i |∂_{b_i} φ_k(r)|²`. -/
lemma orbitalMixtureDirichletIntegrand_nonneg {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : κ → Spatial → ℂ)
    (r : Spatial) :
    0 ≤ ∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i))) := by
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (hw k)
  exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

/-- **Kinetic energy from an occupation-weighted 1-RDM is real and non-negative**:
under the card's smoothness and boundary-decay/integrability conditions on the kernel, the
Laplacian-form kinetic energy equals the non-negative real Dirichlet integral cast to `ℂ`. -/
theorem orbitalMixture_kineticEnergy_eq_real_nonneg {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : κ → Spatial → ℂ)
    (hφ : ∀ k, Differentiable ℝ (φ k))
    (hK : Differentiable ℝ (Function.uncurry (orbitalMixtureKernel w φ)))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry (orbitalMixtureKernel w φ))))
    (hInt_diag1 : ∀ i, Integrable
      (fun x => partialDeriv1 (orbitalMixtureKernel w φ) (b i) x x) (volume : Measure Spatial))
    (hInt_lap : ∀ i, Integrable
      (fun x => (fderiv ℝ (fderiv ℝ (fun u => orbitalMixtureKernel w φ u x)) x (b i)) (b i))
      (volume : Measure Spatial))
    (hInt_mix : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => partialDeriv1 (orbitalMixtureKernel w φ) (b i) x y) x (b i))
      (volume : Measure Spatial)) :
    0 ≤ (1 / 2 : ℝ) * ∫ r : Spatial,
        (∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i)))) ∂(volume : Measure Spatial) ∧
      kineticEnergyFromRDM (orbitalMixtureKernel w φ) =
        Complex.ofReal ((1 / 2 : ℝ) * ∫ r : Spatial,
          (∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i)))) ∂(volume : Measure Spatial)) := by
  have hIbP := kineticEnergyFromRDM_eq_dirichletEnergyFromRDM b (orbitalMixtureKernel w φ)
    hK hF hInt_diag1 hInt_lap hInt_mix
  have hMixFun : mixedTrace b (orbitalMixtureKernel w φ) =
      fun r : Spatial => ((∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i))) : ℝ) : ℂ) :=
    funext fun r => mixedTrace_orbitalMixture_eq b w φ hφ r
  have hDir : dirichletEnergyFromRDM b (orbitalMixtureKernel w φ) =
      Complex.ofReal ((1 / 2 : ℝ) * ∫ r : Spatial,
        (∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i)))) ∂(volume : Measure Spatial)) := by
    have hint : (∫ r : Spatial, mixedTrace b (orbitalMixtureKernel w φ) r ∂(volume : Measure Spatial))
        = Complex.ofReal (∫ r : Spatial,
          (∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i)))) ∂(volume : Measure Spatial)) := by
      rw [hMixFun]
      exact integral_ofReal
    rw [dirichletEnergyFromRDM, hint]
    push_cast
    ring
  have hInt_nonneg : 0 ≤ ∫ r : Spatial,
      (∑ k, w k * (∑ i, Complex.normSq (fderiv ℝ (φ k) r (b i)))) ∂(volume : Measure Spatial) :=
    integral_nonneg (fun r => orbitalMixtureDirichletIntegrand_nonneg b w hw φ r)
  constructor
  · exact mul_nonneg (by norm_num) hInt_nonneg
  · rw [hIbP, hDir]

end OrbitalMixture

end TRDM
