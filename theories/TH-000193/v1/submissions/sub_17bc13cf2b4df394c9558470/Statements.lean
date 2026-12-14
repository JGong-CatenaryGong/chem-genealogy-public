import Definitions
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Complex
open scoped ComplexConjugate
open scoped BigOperators
open MeasureTheory

namespace QPC

lemma density_hasDerivAt (M : QuantumFlow) (r : Point) (t : ℝ) :
    HasDerivAt (fun s => density M.wave r s)
      (2 * (star (M.wave r t) * deriv (fun s => M.wave r s) t).re) t := by
  exact hasDerivAt_normSq (M.time_differentiable r t).hasDerivAt

lemma current_divergence_eq (M : QuantumFlow) (r : Point) (t : ℝ) :
    divergence (fun x => current M.mass (hbar M.constants) M.wave x t) r =
      (hbar M.constants / M.mass) *
        (star (M.wave r t) * laplacian (fun y => M.wave y t) r).im := by
  have hcomp : ∀ i : Fin 3,
      fderiv ℝ (fun x => current M.mass (hbar M.constants) M.wave x t i) r (axis i)
        = (hbar M.constants / M.mass) *
          (star (M.wave r t) *
            coordDeriv i (fun y => coordDeriv i (fun z => M.wave z t) y) r).im := by
    intro i
    have hf : DifferentiableAt ℝ (fun x => M.wave x t) r := M.space_differentiable t r
    have hfi : DifferentiableAt ℝ (fun x => coordDeriv i (fun y => M.wave y t) x) r :=
      M.space_twice_differentiable t i r
    have him := hasFDerivAt_im_star_mul_coord (fun x => M.wave x t) i r hf hfi
    have hscaled := him.const_smul (hbar M.constants / M.mass)
    have hfun : (hbar M.constants / M.mass) • (fun x => (star (M.wave x t) *
        coordDeriv i (fun y => M.wave y t) x).im) =
        (fun x => current M.mass (hbar M.constants) M.wave x t i) := by
      funext x; rfl
    rw [← hfun, hscaled.fderiv]
    rw [smul_apply]
    simp only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [fderiv_star_mul_coord_im (fun x => M.wave x t) i r hf hfi]
  unfold divergence
  simp_rw [hcomp]
  rw [← Finset.mul_sum]
  have hsum : (∑ i : Fin 3,
      (star (M.wave r t) *
        coordDeriv i (fun y => coordDeriv i (fun z => M.wave z t) y) r).im)
      = (star (M.wave r t) *
          ∑ i : Fin 3, coordDeriv i (fun y => coordDeriv i (fun z => M.wave z t) y) r).im := by
    rw [Finset.mul_sum, Complex.im_sum]
  rw [hsum]
  rfl

lemma deriv_density_eq (M : QuantumFlow) (r : Point) (t : ℝ) :
    deriv (fun s => density M.wave r s) t =
      2 * (star (M.wave r t) * deriv (fun s => M.wave r s) t).re :=
  (density_hasDerivAt M r t).deriv

theorem continuity_equation (M : QuantumFlow) (r : Point) (t : ℝ) :
    deriv (fun s => density M.wave r s) t +
      divergence (fun x => current M.mass (hbar M.constants) M.wave x t) r = 0 := by
  rw [deriv_density_eq, current_divergence_eq]
  have hpde := M.schrodinger r t
  have halg := algebra_continuity M.mass_pos (hbar_pos M.constants) hpde
  linarith

lemma current_component_differentiableAt (M : QuantumFlow) (t : ℝ) (i : Fin 3) (r : Point) :
    DifferentiableAt ℝ (fun x => current M.mass (hbar M.constants) M.wave x t i) r := by
  have hf : DifferentiableAt ℝ (fun x => M.wave x t) r := M.space_differentiable t r
  have hfi : DifferentiableAt ℝ (fun x => coordDeriv i (fun y => M.wave y t) x) r :=
    M.space_twice_differentiable t i r
  have hstar : DifferentiableAt ℝ (fun x => star (M.wave x t)) r := hf.star
  have hprod : DifferentiableAt ℝ
      (fun x => star (M.wave x t) * coordDeriv i (fun y => M.wave y t) x) r :=
    hstar.mul hfi
  have him : DifferentiableAt ℝ
      (fun x => (star (M.wave x t) * coordDeriv i (fun y => M.wave y t) x).im) r := by
    exact (Complex.imCLM.differentiableAt).comp r hprod
  exact him.const_mul (hbar M.constants / M.mass)

lemma current_differentiableAt (M : QuantumFlow) (t : ℝ) (r : Point) :
    DifferentiableAt ℝ (fun x => current M.mass (hbar M.constants) M.wave x t) r := by
  rw [differentiableAt_pi]
  intro i
  exact current_component_differentiableAt M t i r

lemma sum_fderiv_current_eq_divergence (M : QuantumFlow) (t : ℝ) (r : Point) :
    (∑ i : Fin 3, (fderiv ℝ (fun x => current M.mass (hbar M.constants) M.wave x t) r)
      (axis i) i) =
      divergence (fun x => current M.mass (hbar M.constants) M.wave x t) r := by
  unfold divergence
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hF : DifferentiableAt ℝ (fun x => current M.mass (hbar M.constants) M.wave x t) r :=
    current_differentiableAt M t r
  have := fderiv_apply hF i
  -- this : fderiv ℝ (fun x => F x i) r = proj i ∘SL fderiv ℝ F r
  rw [this]
  rfl


lemma sum_fderiv_apply_eq_divergence (F : Point → Fin 3 → ℝ) (x : Point)
    (hF : DifferentiableAt ℝ F x) :
    (∑ i : Fin 3, (fderiv ℝ F x) (axis i) i) = divergence F x := by
  unfold divergence
  refine Finset.sum_congr rfl ?_
  intro i hi
  have := fderiv_apply hF i
  rw [this]
  rfl

theorem box_divergence_identity
    (a b : Point) (hle : a ≤ b)
    (F : Point → Fin 3 → ℝ)
    (hFdiff : ∀ x, DifferentiableAt ℝ F x)
    (hFcont : ContinuousOn F (Set.Icc a b))
    (hdivint : IntegrableOn (fun x => divergence F x) (Set.Icc a b) volume) :
    ∫ x in Set.Icc a b, divergence F x = boxBoundaryFlux a b F := by
  have hsum : (fun x : Point => ∑ i : Fin 3,
      (fderiv ℝ F x) (Pi.single i 1) i) = divergence F := by
    funext x
    simpa [axis] using sum_fderiv_apply_eq_divergence F x (hFdiff x)
  have hdim := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    (n := 2) a b hle F (fun x => fderiv ℝ F x) ∅ Set.countable_empty hFcont ?_ ?_
  · simpa [hsum, boxBoundaryFlux, axis] using hdim
  · intro x hx
    exact (hFdiff x).hasFDerivAt
  · simpa [hsum] using hdivint


lemma continuous_coordDeriv_of_contDiff {f : Point → ℂ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Continuous (fun x => coordDeriv i f x) := by
  have happly := hf.continuous_fderiv_apply (by norm_num)
  have hmap : Continuous (fun x : Point => (x, axis i)) :=
    continuous_id.prodMk continuous_const
  have hcomp := happly.comp hmap
  convert hcomp using 1
  ext x
  rfl

lemma continuous_current_of_space_smooth (S : SmoothQuantumFlow) (t : ℝ) :
    Continuous (fun x => current S.flow.mass (hbar S.flow.constants) S.flow.wave x t) := by
  rw [continuous_pi_iff]
  intro i
  have hw : Continuous (fun x => S.flow.wave x t) := (S.space_smooth t).continuous
  have hd : Continuous (fun x => coordDeriv i (fun y => S.flow.wave y t) x) :=
    continuous_coordDeriv_of_contDiff (S.space_smooth t) i
  have hstar : Continuous (fun x => star (S.flow.wave x t)) :=
    continuous_star.comp hw
  have hprod : Continuous (fun x =>
      star (S.flow.wave x t) * coordDeriv i (fun y => S.flow.wave y t) x) :=
    hstar.mul hd
  have him : Continuous (fun x =>
      (star (S.flow.wave x t) * coordDeriv i (fun y => S.flow.wave y t) x).im) :=
    Complex.continuous_im.comp hprod
  exact continuous_const.mul him

lemma deriv_fixed_fst_eq_fderiv_prod {F : ℝ × Point → ℝ} {t : ℝ} {x : Point}
    (hF : DifferentiableAt ℝ F (t, x)) :
    deriv (fun τ => F (τ, x)) t = fderiv ℝ F (t, x) (1, 0) := by
  have hγ : HasDerivAt (fun τ : ℝ => (τ, x)) (1, (0 : Point)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hcomp : HasDerivAt (fun τ : ℝ => F (τ, x))
      (fderiv ℝ F (t, x) (1, (0 : Point))) t :=
    hF.hasFDerivAt.comp_hasDerivAt t hγ
  exact hcomp.deriv

lemma continuous_deriv_fixed_of_contDiff_one {F : ℝ × Point → ℝ}
    (hF : ContDiff ℝ 1 F) (t : ℝ) :
    Continuous (fun x : Point => deriv (fun τ => F (τ, x)) t) := by
  have hcf : Continuous (fun p : ℝ × Point => fderiv ℝ F p) :=
    hF.continuous_fderiv (by norm_num)
  have hcf' : Continuous (fun x : Point => fderiv ℝ F (t, x)) :=
    hcf.comp (continuous_const.prodMk continuous_id)
  have hcomp : Continuous (fun x : Point =>
      (fderiv ℝ F (t, x) : (ℝ × Point) →L[ℝ] ℝ) (1, (0 : Point))) :=
    (ContinuousLinearMap.apply ℝ ℝ (1, (0 : Point))).continuous.comp hcf' 
  have hEq : (fun x : Point => deriv (fun τ => F (τ, x)) t) =
      (fun x : Point => fderiv ℝ F (t, x) (1, (0 : Point))) := by
    funext x
    exact deriv_fixed_fst_eq_fderiv_prod
      ((hF.differentiable (by norm_num)) (t, x))
  rw [hEq]
  convert hcomp using 1

lemma continuous_divergence_current (S : SmoothQuantumFlow) (t : ℝ) :
    Continuous (fun x => divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x) := by
  have hcont := continuous_deriv_fixed_of_contDiff_one S.density_joint_smooth t
  have hEq : (fun x : Point => divergence (fun y =>
        current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x) =
      (fun x : Point => - deriv (fun τ => density S.flow.wave x τ) t) := by
    funext x
    have h := continuity_equation S.flow x t
    linarith
  rw [hEq]
  simpa using hcont.neg

lemma boxParametricDerivative (S : SmoothQuantumFlow) (a b : Point) (t : ℝ) :
    HasFDerivAt (fun τ => ∫ x in Set.Icc a b, density S.flow.wave x τ)
      (∫ x in Set.Icc a b,
        fderiv ℝ (fun τ => density S.flow.wave x τ) t) t := by
  have hk : IsCompact (Set.Icc a b) := isCompact_Icc
  have hfin : volume (Set.Icc a b) ≠ ⊤ := hk.measure_lt_top.ne
  have hF : ContDiff ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => density S.flow.wave x τ)) := by
    convert S.density_joint_smooth using 1
    ext p
    rfl
  have hFon : ContDiffOn ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => density S.flow.wave x τ))
      (Set.univ ×ˢ Set.Icc a b) := by
    exact hF.contDiffOn.mono (by intro p hp; exact Set.mem_univ p)
  exact hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun (τ : ℝ) (x : Point) => density S.flow.wave x τ)
    (x₀ := t) (u := Set.univ) (k := Set.Icc a b) (s := Set.Icc a b)
    Filter.univ_mem hk hfin (subset_rfl) hFon



lemma boxDensityHasDerivAt (S : SmoothQuantumFlow) (a b : Point) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in Set.Icc a b, density S.flow.wave x τ)
      (∫ x in Set.Icc a b, deriv (fun τ => density S.flow.wave x τ) t) t := by
  let g : Point → ℝ := fun x => deriv (fun τ => density S.flow.wave x τ) t
  have hgcont : Continuous g := continuous_deriv_fixed_of_contDiff_one S.density_joint_smooth t
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  have hφ_eq : (fun x : Point => fderiv ℝ (fun τ => density S.flow.wave x τ) t) =
      (fun x : Point => L (g x)) := by
    funext x
    change fderiv ℝ (fun τ => density S.flow.wave x τ) t =
      ContinuousLinearMap.toSpanSingleton ℝ (g x)
    exact (toSpanSingleton_deriv (𝕜 := ℝ) (f := fun τ => density S.flow.wave x τ) (x := t)).symm
  have hLval : (∫ x in Set.Icc a b,
        fderiv ℝ (fun τ => density S.flow.wave x τ) t) 1 =
      ∫ x in Set.Icc a b, g x := by
    change (∫ x : Point, (fun x : Point => fderiv ℝ (fun τ => density S.flow.wave x τ) t) x
        ∂(volume.restrict (Set.Icc a b))) 1 = _
    rw [hφ_eq]
    rw [ContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict (Set.Icc a b)) L g]
    change (ContinuousLinearMap.toSpanSingleton ℝ (∫ x in Set.Icc a b, g x)) 1 = _
    simp [ContinuousLinearMap.toSpanSingleton]
  have hfd := boxParametricDerivative S a b t
  have hderiv := hfd.hasDerivAt
  rwa [hLval] at hderiv



theorem box_balance_law (S : SmoothQuantumFlow) (a b : Point) (hle : a ≤ b) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in Set.Icc a b, density S.flow.wave x τ)
      (-(boxBoundaryFlux a b (fun x =>
        current S.flow.mass (hbar S.flow.constants) S.flow.wave x t))) t := by
  have hder := boxDensityHasDerivAt S a b t
  have hpt : ∀ x : Point,
      deriv (fun τ => density S.flow.wave x τ) t =
        - divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x := by
    intro x
    have h := continuity_equation S.flow x t
    linarith
  have hint_eq : (∫ x in Set.Icc a b, deriv (fun τ => density S.flow.wave x τ) t) =
      - ∫ x in Set.Icc a b,
        divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hFdiff : ∀ x : Point, DifferentiableAt ℝ
      (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x :=
    fun x => current_differentiableAt S.flow t x
  have hFcont : ContinuousOn
      (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) (Set.Icc a b) :=
    (continuous_current_of_space_smooth S t).continuousOn
  have hdivcont : Continuous (fun x : Point =>
      divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x) :=
    continuous_divergence_current S t
  have hdivint : IntegrableOn (fun x : Point =>
      divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x)
      (Set.Icc a b) volume :=
    hdivcont.continuousOn.integrableOn_compact isCompact_Icc
  have hdivthm := box_divergence_identity a b hle
    (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t)
    hFdiff hFcont hdivint
  have hder' := hder
  rw [hint_eq] at hder'
  rwa [hdivthm] at hder'



lemma box_closed_compact (a b : Point) : IsCompact (closure (Set.Icc a b)) := by
  rw [closure_Icc]
  exact isCompact_Icc

def boxDomain (a b : Point) (hle : a ≤ b) : SmoothDomain where
  region := Set.Icc a b
  closure_compact := box_closed_compact a b
  boundaryFlux := boxBoundaryFlux a b
  divergence_theorem := fun F hFdiff hFcont hdivint =>
    box_divergence_identity a b hle F hFdiff hFcont hdivint

lemma domainParametricDerivative (S : SmoothQuantumFlow) (D : SmoothDomain) (t : ℝ) :
    HasFDerivAt (fun τ => ∫ x in D.region, density S.flow.wave x τ)
      (∫ x in D.region,
        fderiv ℝ (fun τ => density S.flow.wave x τ) t) t := by
  have hk : IsCompact (closure D.region) := D.closure_compact
  have hsk : D.region ⊆ closure D.region := subset_closure
  have hvol : volume D.region ≠ ⊤ :=
    ((measure_mono hsk).trans_lt hk.measure_lt_top).ne
  have hF : ContDiff ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => density S.flow.wave x τ)) := by
    convert S.density_joint_smooth using 1
    ext p
    rfl
  have hFon : ContDiffOn ℝ 1 (Function.uncurry
      (fun (τ : ℝ) (x : Point) => density S.flow.wave x τ))
      (Set.univ ×ˢ closure D.region) := by
    exact hF.contDiffOn.mono (by intro p hp; exact Set.mem_univ p)
  exact hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun (τ : ℝ) (x : Point) => density S.flow.wave x τ)
    (x₀ := t) (u := Set.univ) (k := closure D.region) (s := D.region)
    Filter.univ_mem hk hvol hsk hFon

lemma domainDensityHasDerivAt (S : SmoothQuantumFlow) (D : SmoothDomain) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in D.region, density S.flow.wave x τ)
      (∫ x in D.region, deriv (fun τ => density S.flow.wave x τ) t) t := by
  let g : Point → ℝ := fun x => deriv (fun τ => density S.flow.wave x τ) t
  have hgcont : Continuous g := continuous_deriv_fixed_of_contDiff_one S.density_joint_smooth t
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  have hφ_eq : (fun x : Point => fderiv ℝ (fun τ => density S.flow.wave x τ) t) =
      (fun x : Point => L (g x)) := by
    funext x
    change fderiv ℝ (fun τ => density S.flow.wave x τ) t =
      ContinuousLinearMap.toSpanSingleton ℝ (g x)
    exact (toSpanSingleton_deriv (𝕜 := ℝ) (f := fun τ => density S.flow.wave x τ) (x := t)).symm
  have hLval : (∫ x in D.region,
        fderiv ℝ (fun τ => density S.flow.wave x τ) t) 1 =
      ∫ x in D.region, g x := by
    change (∫ x : Point, (fun x : Point => fderiv ℝ (fun τ => density S.flow.wave x τ) t) x
        ∂(volume.restrict D.region)) 1 = _
    rw [hφ_eq]
    rw [ContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict D.region) L g]
    change (ContinuousLinearMap.toSpanSingleton ℝ (∫ x in D.region, g x)) 1 = _
    simp [ContinuousLinearMap.toSpanSingleton]
  have hfd := domainParametricDerivative S D t
  have hderiv := hfd.hasDerivAt
  rwa [hLval] at hderiv

theorem smooth_domain_balance_law (S : SmoothQuantumFlow) (D : SmoothDomain) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in D.region, density S.flow.wave x τ)
      (-(D.boundaryFlux (fun x =>
        current S.flow.mass (hbar S.flow.constants) S.flow.wave x t))) t := by
  have hder := domainDensityHasDerivAt S D t
  have hpt : ∀ x : Point,
      deriv (fun τ => density S.flow.wave x τ) t =
        - divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x := by
    intro x
    have h := continuity_equation S.flow x t
    linarith
  have hint_eq : (∫ x in D.region, deriv (fun τ => density S.flow.wave x τ) t) =
      - ∫ x in D.region,
        divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hFdiff : ∀ x : Point, DifferentiableAt ℝ
      (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x :=
    fun x => current_differentiableAt S.flow t x
  have hFcont : ContinuousOn
      (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) D.region :=
    (continuous_current_of_space_smooth S t).continuousOn
  have hdivcont : Continuous (fun x : Point =>
      divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x) :=
    continuous_divergence_current S t
  have hdivint_closure : IntegrableOn (fun x : Point =>
      divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x)
      (closure D.region) volume :=
    hdivcont.continuousOn.integrableOn_compact D.closure_compact
  have hdivint : IntegrableOn (fun x : Point =>
      divergence (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t) x)
      D.region volume :=
    hdivint_closure.mono_set subset_closure
  have hdivthm := D.divergence_theorem
    (fun y => current S.flow.mass (hbar S.flow.constants) S.flow.wave y t)
    hFdiff hFcont hdivint
  have hder' := hder
  rw [hint_eq] at hder'
  rwa [hdivthm] at hder'

theorem box_balance_law_conserved (S : SmoothQuantumFlow) (a b : Point) (hle : a ≤ b) (t : ℝ)
    (hflux : boxBoundaryFlux a b (fun x =>
      current S.flow.mass (hbar S.flow.constants) S.flow.wave x t) = 0) :
    HasDerivAt (fun τ => ∫ x in Set.Icc a b, density S.flow.wave x τ) 0 t := by
  have h := box_balance_law S a b hle t
  rwa [hflux, neg_zero] at h



theorem current_apply_eq_gradient (m h : ℝ) (Ψ : Point → ℝ → ℂ) (r : Point) (t : ℝ) (i : Fin 3) :
    current m h Ψ r t i =
      (h / m) * (star (Ψ r t) * gradient (fun x => Ψ x t) r i).im := rfl

theorem current_complex_formula (M : QuantumFlow) (r : Point) (t : ℝ) (i : Fin 3) :
    ((current M.mass (hbar M.constants) M.wave r t i : ℝ) : ℂ) =
      (hbar M.constants : ℂ) / (2 * (M.mass : ℂ) * Complex.I) *
        (star (M.wave r t) * coordDeriv i (fun x => M.wave x t) r -
          M.wave r t * star (coordDeriv i (fun x => M.wave x t) r)) := by
  unfold current
  push_cast
  exact current_eq_alt_formula M.mass (hbar M.constants) M.mass_pos (hbar_pos M.constants)
    (M.wave r t) (coordDeriv i (fun x => M.wave x t) r)

theorem density_hasDerivAt_neg_divergence (M : QuantumFlow) (r : Point) (t : ℝ) :
    HasDerivAt (fun s => density M.wave r s)
      (- divergence (fun x => current M.mass (hbar M.constants) M.wave x t) r) t := by
  have hder := density_hasDerivAt M r t
  have hval : 2 * (star (M.wave r t) * deriv (fun s => M.wave r s) t).re =
      - divergence (fun x => current M.mass (hbar M.constants) M.wave x t) r := by
    have hce := continuity_equation M r t
    rw [deriv_density_eq] at hce
    linarith
  rwa [hval] at hder

theorem smooth_domain_balance_law_conserved (S : SmoothQuantumFlow) (D : SmoothDomain) (t : ℝ)
    (hflux : D.boundaryFlux (fun x =>
      current S.flow.mass (hbar S.flow.constants) S.flow.wave x t) = 0) :
    HasDerivAt (fun τ => ∫ x in D.region, density S.flow.wave x τ) 0 t := by
  have h := smooth_domain_balance_law S D t
  rwa [hflux, neg_zero] at h

theorem boxDomain_balance_law (S : SmoothQuantumFlow) (a b : Point) (hle : a ≤ b) (t : ℝ) :
    HasDerivAt (fun τ => ∫ x in (boxDomain a b hle).region, density S.flow.wave x τ)
      (-((boxDomain a b hle).boundaryFlux (fun x =>
        current S.flow.mass (hbar S.flow.constants) S.flow.wave x t))) t :=
  smooth_domain_balance_law S (boxDomain a b hle) t

theorem quantum_probability_continuity :
    (∀ (M : QuantumFlow) (r : Point) (t : ℝ),
      deriv (fun s => density M.wave r s) t +
        divergence (fun x => current M.mass (hbar M.constants) M.wave x t) r = 0) ∧
    (∀ (S : SmoothQuantumFlow) (a b : Point), a ≤ b → ∀ t : ℝ,
      HasDerivAt (fun τ => ∫ x in Set.Icc a b, density S.flow.wave x τ)
        (-(boxBoundaryFlux a b (fun x =>
          current S.flow.mass (hbar S.flow.constants) S.flow.wave x t))) t) ∧
    (∀ (S : SmoothQuantumFlow) (a b : Point), a ≤ b → ∀ t : ℝ,
      boxBoundaryFlux a b (fun x =>
        current S.flow.mass (hbar S.flow.constants) S.flow.wave x t) = 0 →
      HasDerivAt (fun τ => ∫ x in Set.Icc a b, density S.flow.wave x τ) 0 t) ∧
    (∀ (S : SmoothQuantumFlow) (D : SmoothDomain) (t : ℝ),
      HasDerivAt (fun τ => ∫ x in D.region, density S.flow.wave x τ)
        (-(D.boundaryFlux (fun x =>
          current S.flow.mass (hbar S.flow.constants) S.flow.wave x t))) t) := by
  refine ⟨continuity_equation, ?_, ?_, ?_⟩
  · intro S a b hle t
    exact box_balance_law S a b hle t
  · intro S a b hle t hflux
    exact box_balance_law_conserved S a b hle t hflux
  · intro S D t
    exact smooth_domain_balance_law S D t

end QPC
