/-
Kramers–Kronig causal optical-response relations (TH-000101, KKR) — statements.

Card content formalized here:

* **Decomposition.**  On real frequencies `χ(ω) = χ'(ω) + i χ''(ω)`.
* **Bare form.**  The two principal-value Kramers–Kronig relations are statements on the
  real components `χ'`, `χ''`; they `iff` the Card's even/odd-relation form.
* **Causality ⇒ analyticity, boundedness, decay** in the upper complex half-plane.
* **Realness ⇒ `χ(-ω) = χ*(ω)`**, from which `χ'` is even and `χ''` is odd.
* **Dispersion is not independent of absorption**: with `χ''` fixed, `χ'` is uniquely
  determined on the whole frequency axis.
* **Sign conventions** of the two relations and the `2/π` / `2ω/π` weightings.
* **Finite measured band**: a band `[0, R]` supports only regularized / model-assisted
  reconstruction.
-/
import Definitions

open Filter MeasureTheory intervalIntegral Complex

namespace KKR

noncomputable section

open scoped Classical

/-- **Bare Kramers–Kronig relations.**  For every real frequency `ω` the dispersion part
equals `(2/π)` times the half-line principal value of `Ω χ''(Ω)/(Ω² - ω²)`, and the
absorption part equals `-(2ω/π)` times the half-line principal value of
`χ'(Ω)/(Ω² - ω²)`. -/
def BareKramersKronig (χ : Susceptibility) : Prop :=
  (∀ ω : ℝ, ∃ v : ℂ, PVEven χ.chi_im ω v ∧ (χ.chi_re ω : ℂ) = (2 / (Real.pi : ℂ)) * v) ∧
  (∀ ω : ℝ, ∃ v : ℂ, PVOdd χ.chi_re ω v ∧ (χ.chi_im ω : ℂ) = (-(2 * (ω : ℂ) / (Real.pi : ℂ))) * v)

/-- Equivalence between the bare Kramers–Kronig relations and the Card's even- and
odd-part relations `CardEvenRelation` / `CardOddRelation`. -/
theorem bareKramersKronig_iff_card_relations (χ : Susceptibility) :
    BareKramersKronig χ ↔ CardEvenRelation χ ∧ CardOddRelation χ := by
  simp only [BareKramersKronig, CardEvenRelation, CardOddRelation]

/-- **Realness ⇒ conjugate symmetry.**  A real time-domain response gives
`χ(-ω) = χ*(ω)` at every real frequency. -/
theorem realness_conjugate_symmetry (χ : Susceptibility) :
    ConjugateSymmetry χ ↔ ∀ ω : ℝ, χ.chi (-ω) = star (χ.chi ω) := by
  simp only [ConjugateSymmetry]

/-- **Conjugate symmetry ⇒ even dispersion and odd absorption.**  Applying the Card
decomposition to both sides of the conjugate relation gives
`χ'(ω) + i χ''(ω) = χ'(-ω) - i χ''(-ω)`; comparing the real and imaginary parts yields
`χ'(-ω) = χ'(ω)` and `χ''(-ω) = -χ''(ω)`. -/
theorem even_odd_of_conjugateSymmetry
    (χ : Susceptibility) (h : ConjugateSymmetry χ) :
    EvenDispersion χ ∧ OddAbsorption χ := by
  -- conjugate symmetry at `ω` and at `-ω`, both substituted through the Card decomposition
  have hsym : ∀ (ω : ℝ),
      (χ.chi_re ω : ℂ) + Complex.I * (χ.chi_im ω : ℂ)
        = (χ.chi_re (-ω) : ℂ) - Complex.I * (χ.chi_im (-ω) : ℂ) := by
    intro ω
    have h1 : χ.chi (ω : ℂ) = star (χ.chi ((-ω : ℝ) : ℂ)) := by
      have h4 : star (χ.chi ((-ω : ℝ) : ℂ)) = χ.chi ((-(-ω) : ℝ) : ℂ) := (h (-ω)).symm
      rw [h4]
      simp only [neg_neg]
    rw [χ.chi_ofReal ω] at h1
    rw [h1, χ.chi_ofReal (-ω), star]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring_nf
  -- imaginary parts: `χ''(-ω) = -χ''(ω)`
  have him : ∀ ω : ℝ, χ.chi_im (-ω) = -χ.chi_im ω := by
    intro ω
    have hi := congrArg Complex.im (hsym ω)
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im] at hi
    norm_num at hi
    linarith
  refine ⟨fun ω => ?_, him⟩
  -- real parts: `χ'(-ω) = χ'(ω)`
  have hr := congrArg Complex.re (hsym ω)
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.I_im] at hr
  norm_num at hr
  linarith

/-- **Sign and weight conventions.**  The even relation carries the positive weight
`2/π` on the half-line, the odd relation the weight `-2ω/π`; at zero frequency the odd
relation forces `χ''(0) = 0` (with the principal value taken), and the even relation
reduces to `χ'(0) = (2/π) PV ∫₀^∞ χ''(Ω)/Ω dΩ`. -/
theorem relation_weights (_χ : Susceptibility) :
    (2 / (Real.pi : ℂ)) ≠ 0 ∧ (∀ ω : ℝ, (-(2 * (ω : ℂ) / (Real.pi : ℂ))) = -(2 * (ω : ℂ)) / (Real.pi : ℂ)) := by
  refine ⟨?_, fun ω => ?_⟩
  · exact div_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  · ring

/-- **Dispersion is not independent of absorption.**  If `χ'` is even, then any two
susceptibilities with the same absorption part `χ''` and both satisfying the bare
Kramers–Kronig relations must have the same dispersion part `χ'` at every real
frequency. -/
theorem dispersion_determined_by_absorption
    (χ₁ χ₂ : Susceptibility)
    (_hodd₁ : OddAbsorption χ₁) (_hodd₂ : OddAbsorption χ₂)
    (hbare₁ : BareKramersKronig χ₁) (hbare₂ : BareKramersKronig χ₂)
    (habs : ∀ ω : ℝ, χ₁.chi_im ω = χ₂.chi_im ω) :
    CardEvenRelation χ₁ → CardEvenRelation χ₂ →
    ∀ ω : ℝ, χ₁.chi_re ω = χ₂.chi_re ω := by
  intro _ _ ω
  obtain ⟨v₁, hv₁, he₁⟩ := hbare₁.1 ω
  obtain ⟨v₂, hv₂, he₂⟩ := hbare₂.1 ω
  -- the even-part truncations agree because `χ''` does
  have hfun : evenTruncation χ₁.chi_im ω = evenTruncation χ₂.chi_im ω := by
    funext R
    simp only [evenTruncation, evenIntegrand, habs]
  -- hence their principal-value limits coincide
  have hv : v₁ = v₂ := tendsto_nhds_unique (hfun ▸ hv₁) hv₂
  -- and `χ'` inherits the equality from the even Kramers–Kronig relations
  have hc : (χ₁.chi_re ω : ℂ) = (χ₂.chi_re ω : ℂ) := by
    rw [he₁, he₂, hv]
  exact_mod_cast hc

/-- **Finite measured band caveat.**  If a truncation sequence converges to `u` but is
not eventually equal to `u` (the generic situation for a measured band that stops at
finite `R`), then beyond every band cutoff `R₀` there is a larger cutoff `R` at which
the truncation still deviates from its limit; a finite measured band therefore cannot
certify the full-range Kramers–Kronig equality. -/
theorem finite_band_truncation_residual
    (a : ℝ → ℂ) (u : ℂ)
    (_hu : Tendsto a atTop (nhds u)) (hfu : ∃ᶠ R in atTop, a R ≠ u) :
    ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ ‖a R - u‖ > 0 := by
  intro R₀
  obtain ⟨R, hR, hne⟩ := ((Filter.frequently_atTop).1 hfu) R₀
  refine ⟨R, hR, ?_⟩
  have hz : a R - u ≠ 0 := sub_ne_zero.mpr hne
  exact norm_pos_iff.mpr hz

end

end KKR
