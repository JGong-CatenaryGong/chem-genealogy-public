/-
  ChemRelation — Definitions.lean
  Formal relation between:
    Left  : TH-000033 v3 — Kasha–Vavilov Rule (`KashaVavilov`, submission `sub_898aeef261bd6266d3eab5ae`)
    Right : TH-000101 v3 — Kramers–Kronig Causal Optical-Response Relations (`KKR`, submission `sub_750224b48ef20fea4fc9a82f`)

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.

  This module contains:
  1. The symbol-mapping target on the right-hand side: the single-pole
     (Debye/Lorentzian) causal susceptibility `lorentzSusceptibility A Γ`
     with `χ(z) = A/(Γ - i z)`, dispersion `χ'(ω) = AΓ/(Γ²+ω²)` and
     absorption `χ''(ω) = Aω/(Γ²+ω²)` (`lorentzChi`, `lorentzRe`, `lorentzIm`);
  2. The explicit bridge premise bundle `bridgePremise`, whose fields keep every
     modelling hypothesis visible: Left A1 (`RateData`), Left A2 (`0 < ic 0`),
     nondegeneracy `0 < rad 0` and `0 < Γ`, the linewidth/strength identification
     BP1 (`A = rad 0`, `Γ = decay rad ic 0`) and the single-pole response
     identification BP2 (`chi_eq`, `chi_re_eq`, `chi_im_eq`).

  Only the minimal modules actually used are imported (no blanket `import Mathlib`);
  the two accepted artifacts are pulled in through the source-annotated interface
  copies `Proofs.LeftInterface` / `Proofs.RightInterface` (discipline v2 §3).
-/
import Proofs.LeftInterface
import Proofs.RightInterface

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace ChemRelation

/-! ## Right-side construction: the single-pole causal response -/

def lorentzChi (A Γ : ℝ) : ℂ → ℂ := fun z => (A : ℂ) / ((Γ : ℂ) - Complex.I * z)

def lorentzRe (A Γ ω : ℝ) : ℝ := A * Γ / (Γ ^ 2 + ω ^ 2)

def lorentzIm (A Γ ω : ℝ) : ℝ := A * ω / (Γ ^ 2 + ω ^ 2)

theorem lorentz_chi_ofReal {A Γ : ℝ} (hΓ : Γ ≠ 0) (ω : ℝ) :
    lorentzChi A Γ (ω : ℂ) = (lorentzRe A Γ ω : ℂ) + Complex.I * (lorentzIm A Γ ω : ℂ) := by
  have hpos : (0 : ℝ) < Γ ^ 2 + ω ^ 2 := by
    have h1 : 0 < Γ ^ 2 := by
      rcases lt_or_gt_of_ne hΓ.symm with h | h <;> nlinarith
    nlinarith [sq_nonneg ω]
  have hD : ((Γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) ≠ 0 := by
    have hcast : ((Γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) = ((Γ ^ 2 + ω ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_ne_zero]
    exact ne_of_gt hpos
  have hden : ((Γ : ℂ) - Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h
    have him : ((Γ : ℂ) - Complex.I * (ω : ℂ)).im = 0 := by rw [h]; simp
    have hre : ((Γ : ℂ) - Complex.I * (ω : ℂ)).re = 0 := by rw [h]; simp
    simp [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re] at him hre
    exact hΓ (by linarith)
  have hr : ((lorentzRe A Γ ω : ℝ) : ℂ) = (A : ℂ) * (Γ : ℂ) / ((Γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
    simp only [lorentzRe]; push_cast; ring
  have hi : ((lorentzIm A Γ ω : ℝ) : ℂ) = (A : ℂ) * (ω : ℂ) / ((Γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
    simp only [lorentzIm]; push_cast; ring
  rw [lorentzChi, hr, hi, mul_div_assoc', ← add_div, div_eq_div_iff hden hD]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The single-pole (Debye/Lorentzian) causal susceptibility with oscillator
strength `A` and linewidth `Γ`. -/
def lorentzSusceptibility (A Γ : ℝ) (hΓ : Γ ≠ 0) : KKR.Susceptibility where
  chi := lorentzChi A Γ
  chi_re := lorentzRe A Γ
  chi_im := lorentzIm A Γ
  chi_ofReal := lorentz_chi_ofReal hΓ

theorem lorentzRe_zero {A Γ : ℝ} (hΓ : Γ ≠ 0) : lorentzRe A Γ 0 = A / Γ := by
  rw [lorentzRe]
  have h0 : Γ ^ 2 + (0:ℝ) ^ 2 = Γ ^ 2 := by ring
  rw [h0]
  field_simp

theorem lorentz_loss_complement {A Γ : ℝ} (hΓ : Γ ≠ 0) :
    lorentzRe A Γ 0 = 1 - (Γ - A) / Γ := by
  rw [lorentzRe_zero hΓ]
  field_simp
  ring

theorem lorentzIm_zero (A Γ : ℝ) : lorentzIm A Γ 0 = 0 := by
  rw [lorentzIm]; norm_num

theorem star_eq_star (z : ℂ) : KKR.star z = star z := by
  apply Complex.ext <;> simp [KKR.star]

theorem star_lorentz (A Γ ω : ℝ) :
    star ((A : ℂ) / ((Γ : ℂ) - Complex.I * (ω : ℂ))) = (A : ℂ) / ((Γ : ℂ) + Complex.I * (ω : ℂ)) := by
  rw [star_div₀]
  simp

theorem lorentz_conj {A Γ : ℝ} (hΓ : Γ ≠ 0) :
    KKR.ConjugateSymmetry (lorentzSusceptibility A Γ hΓ) := by
  intro ω
  show lorentzChi A Γ ((-ω : ℝ) : ℂ) = KKR.star (lorentzChi A Γ (ω : ℂ))
  rw [star_eq_star, lorentzChi, lorentzChi, star_lorentz]
  congr 1
  push_cast
  ring

theorem lorentz_even_odd {A Γ : ℝ} (hΓ : Γ ≠ 0) :
    KKR.EvenDispersion (lorentzSusceptibility A Γ hΓ) ∧
      KKR.OddAbsorption (lorentzSusceptibility A Γ hΓ) :=
  KKR.even_odd_of_conjugateSymmetry _ (lorentz_conj hΓ)

theorem lorentz_bounded {A Γ : ℝ} (hA : 0 ≤ A) (hΓ : 0 < Γ) :
    KKR.BoundedUpperHalfPlane (lorentzChi A Γ) := by
  refine ⟨A / Γ, fun z hz => ?_⟩
  have hΓne : Γ ≠ 0 := ne_of_gt hΓ
  have hden : ((Γ : ℂ) - Complex.I * z) ≠ 0 := by
    intro h
    have him : (z.im : ℝ) = -Γ := by
      have := congrArg Complex.re h
      simp [Complex.sub_re, Complex.mul_re] at this
      linarith
    linarith
  have hsqrt : Γ ≤ ‖(Γ : ℂ) - Complex.I * z‖ := by
    have hsq : (Γ:ℝ) ^ 2 ≤ ‖(Γ : ℂ) - Complex.I * z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [sq_nonneg (z.re), hz]
    nlinarith [norm_nonneg ((Γ : ℂ) - Complex.I * z)]
  rw [lorentzChi, norm_div, Complex.norm_real, Real.norm_of_nonneg hA]
  exact div_le_div_of_nonneg_left hA hΓ hsqrt



/-! ## Bridge premise bundle / 桥前提 -/

/-- Explicit bridge premise bundle for the relation between TH-000033 (finite
Kasha–Vavilov ladder) and TH-000101 (Kramers–Kronig causal optical response).

* `rateData`  : Left A1 (`KashaVavilov.RateData rad ic N`), inherited verbatim.
* `rad_pos`   : nondegeneracy of the lowest excited state's radiative rate.
* `ic_pos`    : Left A2 / lowest-level nonradiative loss `0 < ic 0`.
* `width_pos` : the response linewidth is strictly positive.
* `strength_eq` / `width_eq` : BP1 linewidth/strength identification
  (`A = rad 0`, `Γ = decay rad ic 0`, both in s⁻¹).
* `chi_eq` / `chi_re_eq` / `chi_im_eq` : BP2 single-pole (Debye/Lorentzian)
  response form; together they pin down the observed susceptibility as
  `χ(z) = A / (Γ - i z)` with dispersion `χ'(ω) = AΓ/(Γ²+ω²)` and absorption
  `χ''(ω) = Aω/(Γ²+ω²)`.
-/
structure bridgePremise (rad ic : ℕ → ℝ) (N : ℕ) (A Γ : ℝ) (χ : KKR.Susceptibility) : Prop where
  rateData : KashaVavilov.RateData rad ic N
  rad_pos : 0 < rad 0
  ic_pos : 0 < ic 0
  width_pos : 0 < Γ
  strength_eq : A = rad 0
  width_eq : Γ = KashaVavilov.decay rad ic 0
  chi_eq : χ.chi = lorentzChi A Γ
  chi_re_eq : χ.chi_re = lorentzRe A Γ
  chi_im_eq : χ.chi_im = lorentzIm A Γ

end ChemRelation
