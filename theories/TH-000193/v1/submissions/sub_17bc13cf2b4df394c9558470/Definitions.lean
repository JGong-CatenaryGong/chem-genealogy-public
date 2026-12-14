import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Complex
open scoped ComplexConjugate
open scoped BigOperators
open MeasureTheory

namespace QPC

abbrev Point : Type := Fin 3 → ℝ

def axis (i : Fin 3) : Point := Pi.single i 1

noncomputable def coordDeriv (i : Fin 3) (f : Point → ℂ) (r : Point) : ℂ :=
  fderiv ℝ f r (axis i)

noncomputable def laplacian (f : Point → ℂ) (r : Point) : ℂ :=
  ∑ i : Fin 3, coordDeriv i (fun x => coordDeriv i f x) r

noncomputable def density (Ψ : Point → ℝ → ℂ) (r : Point) (t : ℝ) : ℝ :=
  Complex.normSq (Ψ r t)

noncomputable def current (m hbar : ℝ) (Ψ : Point → ℝ → ℂ) (r : Point) (t : ℝ) :
    Fin 3 → ℝ :=
  fun i => (hbar / m) * (star (Ψ r t) * coordDeriv i (fun x => Ψ x t) r).im

noncomputable def divergence (F : Point → Fin 3 → ℝ) (r : Point) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun x => F x i) r (axis i)

noncomputable def hbar (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

lemma hbar_pos (C : ChemLean.Kernel.PhysicalConstants) : 0 < hbar C := by
  unfold hbar
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact div_pos C.h_pos h2pi

lemma re_I_mul_ofReal_mul (r : ℝ) (z : ℂ) :
    (Complex.I * (r : ℂ) * z).re = -r * z.im := by
  rw [show Complex.I * (r : ℂ) * z = Complex.I * ((r : ℂ) * z) by ring]
  rw [Complex.I_mul_re, Complex.im_ofReal_mul]
  ring

lemma re_I_mul_ofReal_mul_ofReal (r s : ℝ) :
    (Complex.I * (r : ℂ) * (s : ℂ)).re = 0 := by
  rw [re_I_mul_ofReal_mul]
  simp

lemma algebra_continuity {h m V : ℝ} (hm : 0 < m) (hh : 0 < h)
    {ψ ψ' Δ : ℂ}
    (hpde : Complex.I * (h : ℂ) * ψ' =
      -((h^2 / (2*m) : ℝ) : ℂ) * Δ + (V : ℂ) * ψ) :
    2 * (star ψ * ψ').re = -(h / m) * (star ψ * Δ).im := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hIh : Complex.I * (h : ℂ) ≠ 0 := mul_ne_zero hI hhC
  have hψ' : ψ' = Complex.I * ((h : ℂ) / (2 * (m : ℂ))) * Δ -
      Complex.I * ((V : ℂ) / (h : ℂ)) * ψ := by
    apply mul_left_cancel₀ hIh
    rw [hpde]
    push_cast
    field_simp [hhC, hmC]
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := by rw [pow_two, Complex.I_mul_I]
    rw [hI2]
    ring
  have hstar_norm : star ψ * ψ = (Complex.normSq ψ : ℂ) := by
    rw [Complex.star_def, mul_comm]
    exact Complex.mul_conj ψ
  have h2 : star ψ * ψ' = Complex.I * ((h / (2*m) : ℝ) : ℂ) * (star ψ * Δ) -
      Complex.I * ((V / h : ℝ) : ℂ) * (Complex.normSq ψ : ℂ) := by
    rw [hψ']
    have hcast1 : (↑h / (2 * ↑m) : ℂ) = ((h / (2*m) : ℝ) : ℂ) := by push_cast; ring
    have hcast2 : (↑V / ↑h : ℂ) = ((V / h : ℝ) : ℂ) := by push_cast; ring
    rw [hcast1, hcast2]
    rw [show star ψ * (Complex.I * ((h / (2*m) : ℝ) : ℂ) * Δ -
          Complex.I * ((V / h : ℝ) : ℂ) * ψ)
        = Complex.I * ((h / (2*m) : ℝ) : ℂ) * (star ψ * Δ) -
          Complex.I * ((V / h : ℝ) : ℂ) * (star ψ * ψ) by ring]
    rw [hstar_norm]
  have hre : (star ψ * ψ').re = -(h/(2*m)) * (star ψ * Δ).im := by
    rw [h2, Complex.sub_re, re_I_mul_ofReal_mul, re_I_mul_ofReal_mul_ofReal]
    ring
  rw [hre]
  field_simp [ne_of_gt hm]

lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * (star (f t) * f').re) t := by
  have hstar : HasDerivAt (fun s => star (f s)) (star f') t := h.star
  have hmul : HasDerivAt (fun s => star (f s) * f s)
      (star f' * f t + star (f t) * f') t := hstar.mul h
  have hre : HasDerivAt (fun s => (star (f s) * f s).re)
      (star f' * f t + star (f t) * f').re t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
    simpa [Function.comp_def, Complex.reCLM_apply] using this
  have hfun : (fun s => (star (f s) * f s).re) = (fun s => Complex.normSq (f s)) := by
    funext s
    rw [Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hder : (star f' * f t + star (f t) * f').re = 2 * (star (f t) * f').re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hfun, hder] at hre
  exact hre

lemma fderiv_star_apply (f : Point → ℂ) (r : Point) (v : Point) :
    fderiv ℝ (fun x => star (f x)) r v = star (fderiv ℝ f r v) := by
  rw [fderiv_star]
  simp [ContinuousLinearMap.comp_apply]

lemma hasFDerivAt_im_star_mul_coord (f : Point → ℂ) (i : Fin 3) (r : Point)
    (hf : DifferentiableAt ℝ f r)
    (hfi : DifferentiableAt ℝ (fun x => coordDeriv i f x) r) :
    HasFDerivAt (fun x => (star (f x) * coordDeriv i f x).im)
      (Complex.imCLM.comp (fderiv ℝ (fun x => star (f x) * coordDeriv i f x) r)) r := by
  have hstar : DifferentiableAt ℝ (fun x => star (f x)) r := hf.star
  have hmul : DifferentiableAt ℝ (fun x => star (f x) * coordDeriv i f x) r :=
    hstar.mul hfi
  have him0 := Complex.imCLM.hasFDerivAt.comp r hmul.hasFDerivAt
  convert him0 using 1
  ext x; rfl

lemma fderiv_star_mul_coord_im (f : Point → ℂ) (i : Fin 3) (r : Point)
    (hf : DifferentiableAt ℝ f r)
    (hfi : DifferentiableAt ℝ (fun x => coordDeriv i f x) r) :
    (fderiv ℝ (fun x => star (f x) * coordDeriv i f x) r (axis i)).im
      = (star (f r) * coordDeriv i (coordDeriv i f) r).im := by
  have hstar' := hf.hasFDerivAt.star
  have hpart := hfi.hasFDerivAt
  have hprod := hstar'.mul hpart
  have hfun : ((fun x => star (f x)) * (fun x => coordDeriv i f x)) =
      (fun x => star (f x) * coordDeriv i f x) := rfl
  have key : fderiv ℝ (fun x => star (f x) * coordDeriv i f x) r (axis i)
      = star (coordDeriv i f r) * coordDeriv i f r +
        star (f r) * coordDeriv i (coordDeriv i f) r := by
    rw [← hfun, hprod.fderiv]
    simp [coordDeriv, starL'_apply, mul_comm]
    have hcoord : coordDeriv i f = (fun x => fderiv ℝ f x (axis i)) := rfl
    rw [hcoord, add_comm]
  rw [key]
  simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring_nf

structure QuantumFlow where
  constants : ChemLean.Kernel.PhysicalConstants
  mass : ℝ
  mass_pos : 0 < mass
  wave : Point → ℝ → ℂ
  potential : Point → ℝ → ℝ
  time_differentiable : ∀ r t, DifferentiableAt ℝ (fun s => wave r s) t
  space_differentiable : ∀ t r, DifferentiableAt ℝ (fun x => wave x t) r
  space_twice_differentiable :
    ∀ t i r, DifferentiableAt ℝ (fun x => coordDeriv i (fun y => wave y t) x) r
  schrodinger : ∀ r t,
    Complex.I * ((hbar constants : ℝ) : ℂ) * deriv (fun s => wave r s) t =
      -((hbar constants ^ 2 / (2 * mass) : ℝ) : ℂ) * laplacian (fun x => wave x t) r +
        ((potential r t : ℝ) : ℂ) * wave r t



/-- The spatial gradient of a complex-valued wavefunction, represented by its three
    coordinate partial derivatives in the standard basis of `Fin 3 → ℝ`. -/
noncomputable def gradient (f : Point → ℂ) (r : Point) : Fin 3 → ℂ :=
  fun i => coordDeriv i f r

/-- Complex form of the probability-current definition: the real current component
    `(ℏ/m) Im(Ψ* ∂_i Ψ)` agrees with `ℏ/(2 m i) (Ψ* ∂_i Ψ - Ψ ∂_i Ψ*)`. -/
theorem current_eq_alt_formula (m h : ℝ) (hm : 0 < m) (hh : 0 < h)
    (ψ dψ : ℂ) :
    ((h / m) * (star ψ * dψ).im : ℂ) =
      (h : ℂ) / (2 * (m : ℂ) * Complex.I) *
        (star ψ * dψ - ψ * star dψ) := by
  have hconj : star (star ψ * dψ) = ψ * star dψ := by
    simp [star_mul, mul_comm]
  rw [← hconj]
  rw [Complex.star_def, Complex.sub_conj]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  push_cast
  field_simp [hI, hmC, hhC]

/-- Smooth quantum probability-flow model: a `QuantumFlow` together with spatial C²
    regularity and joint C¹ regularity of the density in `(time, position)`. These
    regularity hypotheses are used for the divergence theorem and differentiation
    under the spatial integral in the integral balance law. -/
structure SmoothQuantumFlow where
  flow : QuantumFlow
  space_smooth : ∀ t, ContDiff ℝ 2 (fun x => flow.wave x t)
  density_joint_smooth :
    ContDiff ℝ 1 (fun p : ℝ × Point => density flow.wave p.2 p.1)

/-- A bounded smooth-boundary region interface. The boundary-flux functional and the
    divergence theorem for the region are stored explicitly as fields so that the
    smooth-domain balance law is conditional on them. -/
structure SmoothDomain where
  region : Set Point
  closure_compact : IsCompact (closure region)
  boundaryFlux : (Point → Fin 3 → ℝ) → ℝ
  divergence_theorem : ∀ (F : Point → Fin 3 → ℝ),
    (∀ x, DifferentiableAt ℝ F x) →
    ContinuousOn F region →
    IntegrableOn (fun x => divergence F x) region volume →
    (∫ x in region, divergence F x) = boundaryFlux F

/-- A closed axis-aligned box `[a,b]` in `ℝ³`. -/
abbrev Box (a b : Point) : Set Point := Set.Icc a b

/-- Outward boundary flux of a vector field through the six faces of an axis-aligned
    box `[a,b]`: each face integral is taken with outward orientation, i.e. the
    front face `x_i = b_i` with normal `+e_i` contributes positively and the back
    face `x_i = a_i` with normal `-e_i` contributes negatively. -/
noncomputable def boxBoundaryFlux (a b : Point) (F : Point → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y : Fin 2 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (i.insertNth (b i) y) i) -
     (∫ y : Fin 2 → ℝ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        F (i.insertNth (a i) y) i))


/-- Probability contained in an axis-aligned box `[a,b]` at time `t`. -/
noncomputable def boxProbability (a b : Point) (Ψ : Point → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in Set.Icc a b, density Ψ x t

/-- Probability contained in a smooth-boundary region at time `t`. -/
noncomputable def regionProbability (D : SmoothDomain) (Ψ : Point → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in D.region, density Ψ x t

/-- Total probability (normalization integral) over all of `ℝ³` at time `t`. -/
noncomputable def totalProbability (Ψ : Point → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x : Point, density Ψ x t

end QPC
