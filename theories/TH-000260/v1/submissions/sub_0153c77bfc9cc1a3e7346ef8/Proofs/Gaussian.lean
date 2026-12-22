import Proofs.Orbital
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian orbital/kernel computations and strict positivity witness (TH-000260)

Proves the exact derivative and Laplacian formulas of isotropic Gaussian orbitals on
`Spatial = EuclideanSpace ℝ (Fin 3)`, establishes all smoothness and integrability (boundary decay)
conditions of the kernel integration-by-parts theorem for rank-one Gaussian 1-RDM kernels, and
derives the exact closed-form Dirichlet trace `mixedTrace = 4 a² c ‖r‖² exp(-2a‖r‖²)` (cast to `ℂ`).
This yields strict positivity of the kinetic energy `T` for `a, c > 0` and later a concrete
normalized antisymmetric Gaussian wavefunction whose kinetic energy is strictly positive.
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate RealInnerProductSpace Topology

noncomputable section

namespace TRDM

section GaussianBasics

private def ipPair : Spatial →L[ℝ] (Spatial →L[ℝ] ℝ) where
  toFun := fun u => innerSL ℝ u
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp
  cont := by fun_prop

private lemma ipPair_apply (u v : Spatial) : ipPair u v = inner ℝ u v := by
  simp [ipPair]

lemma gaussianOrbital_contDiff_two (a : ℝ) : ContDiff ℝ 2 (gaussianOrbital a) := by
  unfold gaussianOrbital
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

lemma gaussianOrbital_differentiable (a : ℝ) : Differentiable ℝ (gaussianOrbital a) :=
  (gaussianOrbital_contDiff_two a).differentiable (by norm_num)

private lemma sq_norm_hasFDerivAt_aux (u : Spatial) :
    HasFDerivAt (fun u : Spatial => ‖u‖ ^ 2) (2 • ipPair u) u :=
  (hasStrictFDerivAt_norm_sq u).hasFDerivAt

private lemma neg_mul_sq_hasFDerivAt_aux (a : ℝ) (u : Spatial) :
    HasFDerivAt (fun u : Spatial => -a * ‖u‖ ^ 2) ((-2 * a : ℝ) • ipPair u) u := by
  have h1 := (hasFDerivAt_const (-a) u).mul (sq_norm_hasFDerivAt_aux u)
  have hL : (-a : ℝ) • (2 • ipPair u) + (‖u‖ ^ 2) • (0 : Spatial →L[ℝ] ℝ)
      = (-2 * a : ℝ) • ipPair u := by
    ext z
    simp [ipPair_apply]
    ring
  rw [hL] at h1
  exact h1

lemma gaussianOrbital_grad_hasFDerivAt (a : ℝ) (u : Spatial) :
    HasFDerivAt (gaussianOrbital a) (gaussianOrbital a u • ((-2 * a : ℝ) • ipPair u)) u :=
  (neg_mul_sq_hasFDerivAt_aux a u).exp

private def gaussLin (a : ℝ) : Spatial →L[ℝ] (Spatial →L[ℝ] ℝ) := (-2 * a : ℝ) • ipPair

lemma gaussianOrbital_fderiv_fun (a : ℝ) :
    fderiv ℝ (gaussianOrbital a) = fun u => gaussianOrbital a u • gaussLin a u := by
  funext u
  have h := (gaussianOrbital_grad_hasFDerivAt a u).fderiv
  rw [h]
  rfl

lemma gaussianOrbital_second_apply (a : ℝ) (x v w : Spatial) :
    (fderiv ℝ (fderiv ℝ (gaussianOrbital a)) x v) w =
      gaussianOrbital a x * ((4 * a ^ 2 * (inner ℝ x v * inner ℝ x w)) + (-2 * a * inner ℝ v w)) := by
  rw [gaussianOrbital_fderiv_fun]
  have hc := gaussianOrbital_grad_hasFDerivAt a x
  have hM : HasFDerivAt (fun u => gaussLin a u) (gaussLin a) x := (gaussLin a).hasFDerivAt
  have hS := hc.smul hM
  have hfun : (fun u => gaussianOrbital a u • gaussLin a u) =
      (gaussianOrbital a • fun u => gaussLin a u) := rfl
  rw [hfun]
  have hfd := hS.fderiv
  rw [hfd]
  simp [gaussLin, ipPair_apply, gaussianOrbital]
  ring

lemma gaussianOrbital_laplacian (a : ℝ) (x : Spatial) :
    Δ (gaussianOrbital a) x = (4 * a ^ 2 * ‖x‖ ^ 2 - 6 * a) * gaussianOrbital a x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ i, (fderiv ℝ (fderiv ℝ (gaussianOrbital a)) x ((stdOrthonormalBasis ℝ Spatial) i))
      ((stdOrthonormalBasis ℝ Spatial) i) =
      gaussianOrbital a x * ((4 * a ^ 2 * (inner ℝ x ((stdOrthonormalBasis ℝ Spatial) i)) ^ 2) + (-2 * a)) := by
    intro i
    rw [gaussianOrbital_second_apply]
    simp [sq]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  have hsum1 : (∑ i, (inner ℝ x ((stdOrthonormalBasis ℝ Spatial) i)) ^ 2) = ‖x‖ ^ 2 := by
    simpa using OrthonormalBasis.sum_sq_inner_left (stdOrthonormalBasis ℝ Spatial) x
  have hsum2 : (∑ _i : Fin (Module.finrank ℝ Spatial), (-2 : ℝ) * a) = (-6 : ℝ) * a := by
    have hfin : Module.finrank ℝ Spatial = 3 := by simp [Spatial]
    simp [hfin]
    ring
  rw [Finset.sum_add_distrib]
  have hfact : (∑ i, (4 : ℝ) * a ^ 2 * (inner ℝ x ((stdOrthonormalBasis ℝ Spatial) i)) ^ 2)
      = (4 : ℝ) * a ^ 2 * ‖x‖ ^ 2 := by
    rw [← Finset.mul_sum, hsum1]
  rw [hfact, hsum2]
  ring

lemma gaussianOrbital_mul_self (a : ℝ) (x : Spatial) :
    gaussianOrbital a x * gaussianOrbital a x = Real.exp (-(2 * a) * ‖x‖ ^ 2) := by
  unfold gaussianOrbital
  rw [← Real.exp_add]
  congr 1
  ring

lemma integrable_gauss_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Spatial => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Spatial) (b := (b : ℂ)) (by simpa using hb) 0 (0 : Spatial)
  have h : Integrable (fun v : Spatial => Complex.exp (-(b : ℂ) * (‖v‖ ^ 2 : ℂ))) := by
    convert h0 using 1
    ext v
    simp
  have heq : (fun v : Spatial => Complex.exp (-(b : ℂ) * (‖v‖ ^ 2 : ℂ))) =
      (fun x : Spatial => (Real.exp (-b * ‖x‖ ^ 2) : ℂ)) := by
    funext x
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have h' : Integrable (fun x : Spatial => (Real.exp (-b * ‖x‖ ^ 2) : ℂ)) :=
    h.congr (Filter.EventuallyEq.of_eq heq)
  exact h'.re

lemma integrable_gauss_norm_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Spatial => ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) := by
  have hbase : Integrable (fun x : Spatial => (2 / b) * Real.exp (-(b / 2) * ‖x‖ ^ 2)) :=
    (integrable_gauss_exp (b := b / 2) (by linarith)).const_mul _
  apply hbase.mono'
  · exact ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2))]
    have hexp : Real.exp (-b * ‖x‖ ^ 2) * Real.exp ((b / 2) * ‖x‖ ^ 2)
        = Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have ht : (b / 2) * ‖x‖ ^ 2 ≤ Real.exp ((b / 2) * ‖x‖ ^ 2) := by
      have h := Real.add_one_le_exp ((b / 2) * ‖x‖ ^ 2)
      linarith
    have hpos : 0 < Real.exp (-b * ‖x‖ ^ 2) := Real.exp_pos _
    have hb' : 0 < 2 / b := by positivity
    have key := mul_le_mul_of_nonneg_right ht (le_of_lt (mul_pos hb' hpos))
    have lhs_eq : ((b / 2) * ‖x‖ ^ 2) * ((2 / b) * Real.exp (-b * ‖x‖ ^ 2))
        = ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) := by
      field_simp
    rw [lhs_eq] at key
    have rhs_eq : (Real.exp ((b / 2) * ‖x‖ ^ 2)) * ((2 / b) * Real.exp (-b * ‖x‖ ^ 2))
        = (2 / b) * (Real.exp (-b * ‖x‖ ^ 2) * Real.exp ((b / 2) * ‖x‖ ^ 2)) := by ring
    rw [rhs_eq, hexp] at key
    exact key

lemma integrable_gauss_norm_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Spatial => ‖x‖ * Real.exp (-b * ‖x‖ ^ 2)) := by
  have h1 := integrable_gauss_exp hb
  have h2 := integrable_gauss_norm_sq_mul_exp hb
  have hdom : Integrable (fun x : Spatial => (‖x‖ ^ 2 + 1 / 4) * Real.exp (-b * ‖x‖ ^ 2)) := by
    have heq : (fun x : Spatial => (‖x‖ ^ 2 + 1 / 4) * Real.exp (-b * ‖x‖ ^ 2)) =
        (fun x => ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) + (1 / 4) * Real.exp (-b * ‖x‖ ^ 2)) := by
      funext x; ring
    rw [heq]
    exact h2.add (h1.const_mul _)
  apply hdom.mono'
  · exact ((continuous_norm).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ * Real.exp (-b * ‖x‖ ^ 2))]
    have hn : ‖x‖ ≤ ‖x‖ ^ 2 + 1 / 4 := by
      nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    have he : 0 ≤ Real.exp (-b * ‖x‖ ^ 2) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hn he

lemma continuous_inner_right (e : Spatial) : Continuous (fun x : Spatial => inner ℝ x e) := by
  exact continuous_id.inner continuous_const

lemma continuous_inner_left (e : Spatial) : Continuous (fun x : Spatial => inner ℝ e x) := by
  exact continuous_const.inner continuous_id

lemma integrable_inner_mul_gauss {b : ℝ} (hb : 0 < b) (e : Spatial) :
    Integrable (fun x : Spatial => inner ℝ x e * Real.exp (-b * ‖x‖ ^ 2)) := by
  have hdom : Integrable (fun x : Spatial => ‖e‖ * (‖x‖ * Real.exp (-b * ‖x‖ ^ 2))) :=
    (integrable_gauss_norm_mul_exp hb).const_mul (‖e‖)
  apply hdom.mono'
  · exact ((continuous_inner_right e).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    have he : 0 ≤ Real.exp (-b * ‖x‖ ^ 2) := (Real.exp_pos _).le
    have h1 := abs_real_inner_le_norm x e
    have h2 : ‖inner ℝ x e * Real.exp (-b * ‖x‖ ^ 2)‖ = |inner ℝ x e| * Real.exp (-b * ‖x‖ ^ 2) := by
      simp [norm_mul, Real.norm_eq_abs]
    rw [h2]
    have hm := mul_le_mul_of_nonneg_right h1 he
    calc |inner ℝ x e| * Real.exp (-b * ‖x‖ ^ 2)
        ≤ (‖x‖ * ‖e‖) * Real.exp (-b * ‖x‖ ^ 2) := hm
      _ = ‖e‖ * (‖x‖ * Real.exp (-b * ‖x‖ ^ 2)) := by ring

lemma integrable_inner_sq_mul_gauss {b : ℝ} (hb : 0 < b) (e : Spatial) :
    Integrable (fun x : Spatial => (inner ℝ x e) ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) := by
  have hdom : Integrable (fun x : Spatial => ‖e‖ ^ 2 * (‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2))) :=
    (integrable_gauss_norm_sq_mul_exp hb).const_mul (‖e‖ ^ 2)
  apply hdom.mono'
  · exact ((((continuous_inner_right e).pow 2)).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    have he : 0 ≤ Real.exp (-b * ‖x‖ ^ 2) := (Real.exp_pos _).le
    have hA : (inner ℝ x e) ^ 2 ≤ (‖x‖ * ‖e‖) ^ 2 := by
      have h1 := abs_real_inner_le_norm x e
      nlinarith [sq_abs (inner ℝ x e), abs_nonneg (inner ℝ x e)]
    have hm := mul_le_mul_of_nonneg_right hA he
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (inner ℝ x e) ^ 2 * Real.exp (-b * ‖x‖ ^ 2))]
    calc (inner ℝ x e) ^ 2 * Real.exp (-b * ‖x‖ ^ 2)
        ≤ (‖x‖ * ‖e‖) ^ 2 * Real.exp (-b * ‖x‖ ^ 2) := hm
      _ = ‖e‖ ^ 2 * (‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) := by ring

lemma integrable_ofReal_complex {f : Spatial → ℝ} (hf : Integrable f (volume : Measure Spatial)) :
    Integrable (fun x : Spatial => Complex.ofReal (f x)) (volume : Measure Spatial) := by
  have h := Complex.ofRealCLM.integrable_comp hf
  simpa [Complex.ofRealCLM_apply] using h

end GaussianBasics

lemma gaussianSlice_contDiff_two (c a : ℝ) (y : Spatial) :
    ContDiff ℝ 2 (fun u : Spatial => c * gaussianOrbital a u * gaussianOrbital a y) :=
  (contDiff_const.mul (gaussianOrbital_contDiff_two a)).mul contDiff_const

lemma gaussianSlice_fderiv_diff (c a : ℝ) (y : Spatial) :
    Differentiable ℝ (fderiv ℝ (fun u : Spatial => c * gaussianOrbital a u * gaussianOrbital a y)) :=
  (gaussianSlice_contDiff_two c a y).fderiv_right (m := 1) (by norm_num) |>.differentiable (by norm_num)

lemma gaussianSlice_real_fderiv_apply (c a : ℝ) (x y v : Spatial) :
    fderiv ℝ (fun u => c * gaussianOrbital a u * gaussianOrbital a y) x v =
      (c * (-2 * a) * inner ℝ x v) * (gaussianOrbital a x * gaussianOrbital a y) := by
  have hfun : (fun u => c * gaussianOrbital a u * gaussianOrbital a y) =
      (fun u => (c * gaussianOrbital a y) * gaussianOrbital a u) := by
    funext u; ring
  rw [hfun, fderiv_const_mul (gaussianOrbital_differentiable a x) (c * gaussianOrbital a y)]
  simp only [smul_apply, smul_eq_mul]
  rw [gaussianOrbital_fderiv_fun]
  simp [gaussLin, ipPair_apply, smul_eq_mul]
  ring

section GaussianKernel

lemma gaussianKernel_uncurried_contDiff (c a : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (gaussianKernel c a)) := by
  have hproj1 : ContDiff ℝ 2 (fun p : Spatial × Spatial => gaussianOrbital a p.1) := by
    have h := (gaussianOrbital_contDiff_two a).comp (ContinuousLinearMap.fst ℝ Spatial Spatial).contDiff
    simpa [Function.comp_def] using h
  have hproj2 : ContDiff ℝ 2 (fun p : Spatial × Spatial => gaussianOrbital a p.2) := by
    have h := (gaussianOrbital_contDiff_two a).comp (ContinuousLinearMap.snd ℝ Spatial Spatial).contDiff
    simpa [Function.comp_def] using h
  have hR : ContDiff ℝ 2 (fun p : Spatial × Spatial => c * gaussianOrbital a p.1 * gaussianOrbital a p.2) :=
    (contDiff_const.mul hproj1).mul hproj2
  have hclm : ContDiff ℝ 2 (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) := Complex.ofRealCLM.contDiff
  have hfeq : Function.uncurry (gaussianKernel c a) =
      (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘
        (fun p : Spatial × Spatial => c * gaussianOrbital a p.1 * gaussianOrbital a p.2) := by
    funext p
    simp [Function.uncurry, gaussianKernel, Complex.ofRealCLM_apply]
  rw [hfeq]
  exact hclm.comp hR

lemma gaussianKernel_differentiable_uncurried (c a : ℝ) :
    Differentiable ℝ (Function.uncurry (gaussianKernel c a)) :=
  differentiable_of_contDiff_two (gaussianKernel_uncurried_contDiff c a)

lemma gaussianKernel_fderiv_differentiable_uncurried (c a : ℝ) :
    Differentiable ℝ (fderiv ℝ (Function.uncurry (gaussianKernel c a))) :=
  differentiable_fderiv_of_contDiff_two (gaussianKernel_uncurried_contDiff c a)

lemma partialDeriv1_gaussianKernel (c a : ℝ) (v x y : Spatial) :
    partialDeriv1 (gaussianKernel c a) v x y =
      Complex.ofReal (fderiv ℝ (fun u => c * gaussianOrbital a u * gaussianOrbital a y) x v) := by
  unfold partialDeriv1 gaussianKernel
  exact fderiv_ofReal_cast_apply ((gaussianSlice_contDiff_two c a y).differentiable (by norm_num) x) v


/-- Closed pointwise first partial derivative of the Gaussian kernel. -/
lemma partialDeriv1_gaussianKernel_eq (c a : ℝ) (v x y : Spatial) :
    partialDeriv1 (gaussianKernel c a) v x y =
      Complex.ofReal ((c * (-2 * a) * inner ℝ x v) * (gaussianOrbital a x * gaussianOrbital a y)) := by
  rw [partialDeriv1_gaussianKernel, gaussianSlice_real_fderiv_apply]

lemma hasFDerivAt_inner_right (e x : Spatial) :
    HasFDerivAt (fun u : Spatial => inner ℝ u e) (innerSL ℝ e) x := by
  have h : HasFDerivAt (fun u : Spatial => (innerSL ℝ e) u) (innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => by
    change inner ℝ u e = inner ℝ e u
    exact real_inner_comm _ _))

lemma differentiable_inner_right (e : Spatial) : Differentiable ℝ (fun u : Spatial => inner ℝ u e) :=
  fun x => (hasFDerivAt_inner_right e x).differentiableAt

lemma slice_gaussian_fderiv_ofReal_diff (c a : ℝ) (y : Spatial) :
    Differentiable ℝ (fderiv ℝ (fun u : Spatial => gaussianKernel c a u y)) := by
  have heq : fderiv ℝ (fun u : Spatial => gaussianKernel c a u y) =
      fun u => Complex.ofRealCLM.comp (fderiv ℝ (fun w => c * gaussianOrbital a w * gaussianOrbital a y) u) := by
    funext u
    apply ContinuousLinearMap.ext
    intro v
    exact fderiv_ofReal_cast_apply
      ((gaussianSlice_contDiff_two c a y).differentiable (by norm_num) u) v
  rw [heq]
  let Lcomp : (Spatial →L[ℝ] ℝ) →L[ℝ] (Spatial →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ Spatial ℝ ℂ) Complex.ofRealCLM
  have hf := gaussianSlice_fderiv_diff c a y
  intro u
  have hcomp := (Lcomp.hasFDerivAt (x := fderiv ℝ (fun w => c * gaussianOrbital a w * gaussianOrbital a y) u)).comp
    u ((hf u).hasFDerivAt)
  exact hcomp.differentiableAt

lemma partialDeriv1_gaussianKernel_slice_fderiv_eq (c a : ℝ) (x v : Spatial) :
    (fderiv ℝ (fderiv ℝ (fun u => gaussianKernel c a u x)) x v) v =
      Complex.ofReal (fderiv ℝ
        (fun u => (c * (-2 * a) * inner ℝ u v) * (gaussianOrbital a u * gaussianOrbital a x)) x v) := by
  have hdiff := slice_gaussian_fderiv_ofReal_diff c a x
  rw [← fderiv_eval_apply_eq (f := fun u => gaussianKernel c a u x) (x := x) (v := v) (w := v) (hdiff x)]
  have hfun : (fun u => fderiv ℝ (fun u' => gaussianKernel c a u' x) u v) =
      (fun u => Complex.ofReal
        ((c * (-2 * a) * inner ℝ u v) * (gaussianOrbital a u * gaussianOrbital a x))) := by
    funext u
    have hp := partialDeriv1_gaussianKernel_eq c a v u x
    unfold partialDeriv1 at hp
    exact hp
  rw [hfun]
  apply fderiv_ofReal_cast_apply
  have hfun2 : (fun u => (c * (-2 * a) * inner ℝ u v) * (gaussianOrbital a u * gaussianOrbital a x)) =
      fun u => (c * (-2 * a)) * (inner ℝ u v * gaussianOrbital a u) * gaussianOrbital a x := by
    funext u; ring
  rw [hfun2]
  have hd1 : DifferentiableAt ℝ (fun u => inner ℝ u v * gaussianOrbital a u) x :=
    (differentiable_inner_right v x).mul (gaussianOrbital_differentiable a x)
  exact (hd1.const_mul (c * (-2 * a))).mul (differentiableAt_const (gaussianOrbital a x))

lemma gaussianSlice_fderiv_P_eval (c a : ℝ) (x e w : Spatial) :
    fderiv ℝ (fun u => c * (-2 * a) * inner ℝ u e) x w = (c * (-2 * a)) * inner ℝ e w := by
  rw [show (fun u => c * (-2 * a) * inner ℝ u e) =
      (fun u => (c * (-2 * a)) * inner ℝ u e) from rfl]
  rw [fderiv_const_mul (differentiable_inner_right e x) (c * (-2 * a))]
  simp only [smul_apply, smul_eq_mul]
  rw [(hasFDerivAt_inner_right e x).fderiv]
  simp [innerSL_apply_apply]

lemma gaussianSlice_fderiv_Q_eval (a : ℝ) (x w : Spatial) :
    fderiv ℝ (fun u => gaussianOrbital a u * gaussianOrbital a x) x w =
      -2 * a * inner ℝ x w * (gaussianOrbital a x * gaussianOrbital a x) := by
  rw [show (fun u => gaussianOrbital a u * gaussianOrbital a x) =
      (fun u => gaussianOrbital a x * gaussianOrbital a u) by funext u; ring]
  rw [fderiv_const_mul (gaussianOrbital_differentiable a x) (gaussianOrbital a x)]
  simp only [smul_apply, smul_eq_mul]
  rw [gaussianOrbital_fderiv_fun]
  simp only [smul_apply, smul_eq_mul]
  simp [gaussLin, ipPair_apply]
  ring

lemma gaussian_lapSummand_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (i : ι) (x : Spatial) :
    (fderiv ℝ (fderiv ℝ (fun u => gaussianKernel c a u x)) x (b i)) (b i) =
      Complex.ofReal ((4 * a ^ 2 * c) * ((inner ℝ x (b i)) ^ 2 * Real.exp (-(2 * a) * ‖x‖ ^ 2)) +
        (-2 * a * c * inner ℝ (b i) (b i)) * Real.exp (-(2 * a) * ‖x‖ ^ 2)) := by
  rw [partialDeriv1_gaussianKernel_slice_fderiv_eq]
  apply congrArg Complex.ofReal
  have hp : DifferentiableAt ℝ (fun u => c * (-2 * a) * inner ℝ u (b i)) x :=
    (differentiable_inner_right (b i) x).const_mul (c * (-2 * a))
  have hQ : DifferentiableAt ℝ (fun u => gaussianOrbital a u * gaussianOrbital a x) x :=
    (gaussianOrbital_differentiable a x).mul (differentiableAt_const (gaussianOrbital a x))
  have hmul := fderiv_mul hp hQ
  have hpeq : (fun u => (c * (-2 * a) * inner ℝ u (b i)) * (gaussianOrbital a u * gaussianOrbital a x)) =
      ((fun u => c * (-2 * a) * inner ℝ u (b i))) * (fun u => gaussianOrbital a u * gaussianOrbital a x) := rfl
  rw [hpeq, hmul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [gaussianSlice_fderiv_Q_eval]
  rw [gaussianSlice_fderiv_P_eval]
  rw [← gaussianOrbital_mul_self]
  ring


lemma partialDeriv1_gaussianKernel_diag_closed (c a : ℝ) (e x : Spatial) :
    partialDeriv1 (gaussianKernel c a) e x x =
      Complex.ofReal ((c * (-2 * a)) * (inner ℝ x e * Real.exp (-(2 * a) * ‖x‖ ^ 2))) := by
  rw [partialDeriv1_gaussianKernel_eq]
  apply congrArg Complex.ofReal
  rw [← gaussianOrbital_mul_self]
  ring

lemma gaussianKernel_integrable_diag1 {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (ha : 0 < a) (i : ι) :
    Integrable (fun x => partialDeriv1 (gaussianKernel c a) (b i) x x) (volume : Measure Spatial) := by
  have hreal : Integrable (fun x : Spatial => (c * (-2 * a)) *
      (inner ℝ x (b i) * Real.exp (-(2 * a) * ‖x‖ ^ 2))) (volume : Measure Spatial) :=
    (integrable_inner_mul_gauss (b := 2 * a) (by linarith) (b i)).const_mul (c * (-2 * a))
  exact (integrable_ofReal_complex hreal).congr
    (Filter.Eventually.of_forall (fun x => (partialDeriv1_gaussianKernel_diag_closed c a (b i) x).symm))

lemma mixedSummand_gaussian_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (i : ι) (x : Spatial) :
    fderiv ℝ (fun y => partialDeriv1 (gaussianKernel c a) (b i) x y) x (b i) =
      Complex.ofReal ((4 * a ^ 2 * c) * ((inner ℝ x (b i)) ^ 2 * Real.exp (-(2 * a) * ‖x‖ ^ 2))) := by
  have hyfun : (fun y => partialDeriv1 (gaussianKernel c a) (b i) x y) =
      (fun y => Complex.ofReal
        ((((c * (-2 * a) * inner ℝ x (b i)) * gaussianOrbital a x) * gaussianOrbital a y))) := by
    funext y
    rw [partialDeriv1_gaussianKernel_eq]
    apply congrArg Complex.ofReal
    ring
  rw [hyfun]
  let G : ℝ := (c * (-2 * a) * inner ℝ x (b i)) * gaussianOrbital a x
  have hGdiff : DifferentiableAt ℝ (fun y => G * gaussianOrbital a y) x :=
    (gaussianOrbital_grad_hasFDerivAt a x).const_mul G |>.differentiableAt
  have hchange : (fun y => Complex.ofReal
        ((((c * (-2 * a) * inner ℝ x (b i)) * gaussianOrbital a x) * gaussianOrbital a y))) =
      (fun y => ((G * gaussianOrbital a y : ℝ) : ℂ)) := rfl
  rw [hchange]
  have hf := fderiv_ofReal_cast_apply (f := fun y => G * gaussianOrbital a y) hGdiff (b i)
  rw [hf]
  apply congrArg Complex.ofReal
  rw [fderiv_const_mul (gaussianOrbital_differentiable a x) G]
  simp only [smul_apply, smul_eq_mul]
  rw [gaussianOrbital_fderiv_fun]
  simp only [smul_apply, smul_eq_mul, gaussLin, ipPair_apply, G]
  rw [← gaussianOrbital_mul_self]
  ring

lemma gaussianKernel_integrable_mix {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (ha : 0 < a) (i : ι) :
    Integrable (fun x => fderiv ℝ (fun y => partialDeriv1 (gaussianKernel c a) (b i) x y) x (b i))
      (volume : Measure Spatial) := by
  have hreal : Integrable (fun x : Spatial => (4 * a ^ 2 * c) *
      ((inner ℝ x (b i)) ^ 2 * Real.exp (-(2 * a) * ‖x‖ ^ 2))) (volume : Measure Spatial) :=
    (integrable_inner_sq_mul_gauss (b := 2 * a) (by linarith) (b i)).const_mul (4 * a ^ 2 * c)
  exact (integrable_ofReal_complex hreal).congr
    (Filter.Eventually.of_forall (fun x => (mixedSummand_gaussian_eq b c a i x).symm))

lemma gaussianKernel_integrable_lap {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (ha : 0 < a) (i : ι) :
    Integrable (fun x => (fderiv ℝ (fderiv ℝ (fun u => gaussianKernel c a u x)) x (b i)) (b i))
      (volume : Measure Spatial) := by
  have hC : Integrable (fun x : Spatial => (4 * a ^ 2 * c) *
      ((inner ℝ x (b i)) ^ 2 * Real.exp (-(2 * a) * ‖x‖ ^ 2))) (volume : Measure Spatial) :=
    (integrable_inner_sq_mul_gauss (b := 2 * a) (by linarith) (b i)).const_mul (4 * a ^ 2 * c)
  have hA : Integrable (fun x : Spatial => (-2 * a * c * inner ℝ (b i) (b i)) *
      Real.exp (-(2 * a) * ‖x‖ ^ 2)) (volume : Measure Spatial) :=
    (integrable_gauss_exp (b := 2 * a) (by linarith)).const_mul (-2 * a * c * inner ℝ (b i) (b i))
  have hsum := hC.add hA
  exact (integrable_ofReal_complex hsum).congr
    (Filter.Eventually.of_forall (fun x => (gaussian_lapSummand_eq b c a i x).symm))

/-- All five smoothness and decay/integrability conditions of the kernel integration-by-parts
theorem hold for Gaussian rank-one kernels when `a > 0`. -/
theorem gaussianKernel_kineticEnergy_eq_dirichletEnergy {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (ha : 0 < a) :
    kineticEnergyFromRDM (gaussianKernel c a) = dirichletEnergyFromRDM b (gaussianKernel c a) :=
  kineticEnergyFromRDM_eq_dirichletEnergyFromRDM b (gaussianKernel c a)
    (gaussianKernel_differentiable_uncurried c a) (gaussianKernel_fderiv_differentiable_uncurried c a)
    (gaussianKernel_integrable_diag1 b c a ha) (gaussianKernel_integrable_lap b c a ha)
    (gaussianKernel_integrable_mix b c a ha)

/-- Closed form of the diagonal mixed-gradient trace of a Gaussian 1-RDM kernel:
`mixedTrace = 4 a² c ‖r‖² exp(-2a‖r‖²)` (cast to `ℂ`). -/
theorem mixedTrace_gaussianKernel_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) (c a : ℝ) (r : Spatial) :
    mixedTrace b (gaussianKernel c a) r =
      Complex.ofReal ((4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2))) := by
  unfold mixedTrace
  have hsum : (∑ i, fderiv ℝ (fun y => partialDeriv1 (gaussianKernel c a) (b i) r y) r (b i)) =
      ∑ i, Complex.ofReal
        ((4 * a ^ 2 * c) * ((inner ℝ r (b i)) ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact mixedSummand_gaussian_eq b c a i r
  rw [hsum]
  rw [← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  have hfact : ∀ i, (4 * a ^ 2 * c) * ((inner ℝ r (b i)) ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2)) =
      ((4 * a ^ 2 * c) * Real.exp (-(2 * a) * ‖r‖ ^ 2)) * (inner ℝ r (b i)) ^ 2 := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => hfact i), ← Finset.mul_sum]
  have hsum1 : (∑ i, (inner ℝ r (b i)) ^ 2) = ‖r‖ ^ 2 := by
    simpa using OrthonormalBasis.sum_sq_inner_left b r
  rw [hsum1]
  ring

lemma gaussianDirichletIntegrand_integrable {c a : ℝ} (ha : 0 < a) :
    Integrable (fun r : Spatial => (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2)))
      (volume : Measure Spatial) :=
  (integrable_gauss_norm_sq_mul_exp (b := 2 * a) (by linarith)).const_mul (4 * a ^ 2 * c)

lemma gaussianDirichletIntegrand_nonneg {c a : ℝ} (hc : 0 ≤ c) (r : Spatial) :
    0 ≤ (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2)) := by
  have ha2 : 0 ≤ 4 * a ^ 2 * c := by positivity
  have hr2 : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
  have he : 0 < Real.exp (-(2 * a) * ‖r‖ ^ 2) := Real.exp_pos _
  exact mul_nonneg ha2 (mul_nonneg hr2 he.le)

lemma gaussianDirichletIntegrand_continuous {c a : ℝ} :
    Continuous (fun r : Spatial => (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2))) := by
  fun_prop

lemma gaussianDirichlet_integral_pos {c a : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < ∫ r : Spatial, (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2))
      ∂(volume : Measure Spatial) := by
  have hne : (4 * a ^ 2 * c) * (‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ^ 2 *
      Real.exp (-(2 * a) * ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ^ 2)) ≠ 0 := by
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ = 1 := by simp
    rw [hnorm]
    have hc0 : (0 : ℝ) < 4 * a ^ 2 * c * (1 ^ 2 * Real.exp (-(2 * a) * 1 ^ 2)) := by positivity
    exact ne_of_gt hc0
  exact integral_pos_of_integrable_nonneg_ne_zero gaussianDirichletIntegrand_continuous
    (gaussianDirichletIntegrand_integrable ha) (fun r => gaussianDirichletIntegrand_nonneg hc.le r) hne

/-- **Strictly positive Gaussian kinetic energy (explicit value)**: for `a, c > 0` the card's
Laplacian kinetic energy `-1/2 ∫ [Δ₁ γ₁]_{diag}` equals a strictly positive real Dirichlet integral. -/
theorem gaussianKernel_kineticEnergy_eq_posDirichlet {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) {c a : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < (1 / 2 : ℝ) * ∫ r : Spatial,
        (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2)) ∂(volume : Measure Spatial) ∧
      kineticEnergyFromRDM (gaussianKernel c a) =
        Complex.ofReal ((1 / 2 : ℝ) * ∫ r : Spatial,
          (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2)) ∂(volume : Measure Spatial)) := by
  have hIbP := gaussianKernel_kineticEnergy_eq_dirichletEnergy b c a ha
  have hMixFun : mixedTrace b (gaussianKernel c a) =
      fun r : Spatial => Complex.ofReal ((4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2))) :=
    funext fun r => mixedTrace_gaussianKernel_eq b c a r
  have hIntCast : (∫ r : Spatial, mixedTrace b (gaussianKernel c a) r ∂(volume : Measure Spatial))
      = Complex.ofReal (∫ r : Spatial,
        (4 * a ^ 2 * c) * (‖r‖ ^ 2 * Real.exp (-(2 * a) * ‖r‖ ^ 2)) ∂(volume : Measure Spatial)) := by
    rw [hMixFun]
    exact integral_ofReal
  have hpos := gaussianDirichlet_integral_pos (c := c) (a := a) ha hc
  constructor
  · exact mul_pos (by norm_num) hpos
  · rw [hIbP, dirichletEnergyFromRDM, hIntCast]
    push_cast
    ring

/-- Existential positive real value form (non-triviality witness for kinetic energy reality and
strict positivity of a non-trivial 1-RDM kinetic energy). -/
theorem gaussianKernel_kineticEnergy_strict_pos {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial) {c a : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ T_real : ℝ, 0 < T_real ∧
      kineticEnergyFromRDM (gaussianKernel c a) = Complex.ofReal T_real := by
  obtain ⟨hpos, heq⟩ := gaussianKernel_kineticEnergy_eq_posDirichlet b ha hc
  exact ⟨_, hpos, heq⟩

end GaussianKernel

end TRDM
