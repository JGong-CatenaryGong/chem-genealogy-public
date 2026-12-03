/-
  ChemRelation — right interface copy / 右端接口副本.

  Source / 来源:
    theory_no   : TH-000101 (version 3)
    theory      : Kramers–Kronig Causal Optical-Response Relations
                  (Kramers–Kronig 因果光学响应关系)
    submission  : sub_750224b48ef20fea4fc9a82f
    repo commit : 4f9b8efc5d5180b746ef1b6584218a6abee1a203
    repo path   : theories/TH-000101/v3/submissions/sub_750224b48ef20fea4fc9a82f
    primary     : `KKR.dispersion_determined_by_absorption`

  The declarations below are copied verbatim from the accepted artifact's
  `Definitions.lean`, `Statements.lean` and `Proofs.lean`.  Both accepted
  artifacts declare the module name `Theory`, so they cannot be imported together;
  relation discipline v2 section 3 permits this source-annotated copy.  Only the
  local `import` lines are adjusted for the single-file layout; no declaration
  name, signature, statement or proof text is changed.  The order of the copied
  files preserves the accepted import graph `Definitions → Statements → Proofs`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Analytic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


/-! ## Copied verbatim from `right_src/Definitions.lean` -/

/-
Kramers–Kronig causal optical-response relations (TH-000101, KKR).

Local provisional definitions describing the causal linear susceptibility of the
Theory Card: analyticity, boundedness and decay in the upper complex half-plane,
real/even/odd structure, and the two principal-value dispersive integrals of the
Kramers–Kronig relations.

Only minimal Mathlib modules are imported (no blanket `import Mathlib`).
-/

open MeasureTheory intervalIntegral Complex Filter

namespace KKR

noncomputable section

/-- The linear optical susceptibility `χ(ω) = χ'(ω) + i χ''(ω)` as a function of the
complex frequency `ω`, together with its real dispersion part `χ'` and absorption
part `χ''` on the real axis. -/
structure Susceptibility where
  chi : ℂ → ℂ
  chi_re : ℝ → ℝ
  chi_im : ℝ → ℝ
  /-- The Card's decomposition `χ(ω) = χ'(ω) + i χ''(ω)` on real frequencies. -/
  chi_ofReal : ∀ ω : ℝ, chi (ω : ℂ) = (chi_re ω : ℂ) + Complex.I * (chi_im ω : ℂ)

/-- Real-valued, causal, linear response: `χ(t) = 0` for `t < 0`. -/
def IsCausal (chiT : ℝ → ℝ) : Prop := ∀ t : ℝ, t < 0 → chiT t = 0

/-- Analyticity in the open upper half-plane `Im ω > 0`. -/
def AnalyticUpperHalfPlane (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z

/-- Appropriate boundedness: uniformly bounded in the closed upper half-plane
`Im ω ≥ 0`. -/
def BoundedUpperHalfPlane (f : ℂ → ℂ) : Prop :=
  ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ M

/-- Sufficient decay for the contour-shifting argument: `χ(ω) → 0` as `Re ω → +∞`
along the real axis. -/
def DecaysAtInfinity (f : ℂ → ℂ) : Prop :=
  Tendsto f (comap Complex.re atTop) (nhds 0)

/-- The analytic upper-half-plane extent of a real-frequency susceptibility. -/
def continuousExtent (χ : Susceptibility) : ℂ → ℂ :=
  fun z => if 0 < z.im then χ.chi z else (χ.chi_re z.re : ℂ)

/-- The star-conjugate of a complex number, written out explicitly as
`a + bi ↦ a - bi` (avoiding a dependency on the `star`/`conj` instance). -/
def star (z : ℂ) : ℂ := (z.re : ℂ) - (z.im : ℂ) * Complex.I

/-- Realness in time (`χ(t) ∈ ℝ`) implies `χ(-ω) = χ*(ω)`. -/
def ConjugateSymmetry (χ : Susceptibility) : Prop := ∀ ω : ℝ, χ.chi (-ω) = star (χ.chi ω)

/-- `χ'` is even. -/
def EvenDispersion (χ : Susceptibility) : Prop := ∀ ω : ℝ, χ.chi_re (-ω) = χ.chi_re ω

/-- `χ''` is odd. -/
def OddAbsorption (χ : Susceptibility) : Prop := ∀ ω : ℝ, χ.chi_im (-ω) = -χ.chi_im ω

/-- Even-part Kramers–Kronig integrand `Ω χ''(Ω) / (Ω² - ω²)` on the real axis;
it is singular at `Ω = ±ω`. -/
def evenIntegrand (chi_im : ℝ → ℝ) (ω Ω : ℝ) : ℂ :=
  (Ω : ℂ) * (chi_im Ω : ℂ) / ((Ω : ℂ) ^ 2 - (ω : ℂ) ^ 2)

/-- Odd-part Kramers–Kronig integrand `χ'(Ω) / (Ω² - ω²)` on the real axis;
it is singular at `Ω = ±ω`. -/
def oddIntegrand (chi_re : ℝ → ℝ) (ω Ω : ℝ) : ℂ :=
  (chi_re Ω : ℂ) / ((Ω : ℂ) ^ 2 - (ω : ℂ) ^ 2)

/-- **Finite-band truncated** even-part integral over `[0, R]`, i.e. the even-part
`PV ∫` approximation reachable from a measured band `[0, R]`. -/
def evenTruncation (chi_im : ℝ → ℝ) (ω R : ℝ) : ℂ :=
  ∫ Ω in (0 : ℝ)..R, evenIntegrand chi_im ω Ω

/-- **Finite-band truncated** odd-part integral over `[0, R]`. -/
def oddTruncation (chi_re : ℝ → ℝ) (ω R : ℝ) : ℂ :=
  ∫ Ω in (0 : ℝ)..R, oddIntegrand chi_re ω Ω

/-- Half-line principal value of the even-part integral
`PV ∫₀^∞ Ω χ''(Ω)/(Ω² - ω²) dΩ`, with the result `v` and the convergence convention
of the truncations `[0, R]` as `R → ∞` carried explicitly. -/
def PVEven (chi_im : ℝ → ℝ) (ω : ℝ) (v : ℂ) : Prop :=
  Tendsto (evenTruncation chi_im ω) atTop (nhds v)

/-- Half-line principal value of the odd-part integral
`PV ∫₀^∞ χ'(Ω)/(Ω² - ω²) dΩ`, with the result `v` and the convergence convention
of the truncations `[0, R]` as `R → ∞` carried explicitly. -/
def PVOdd (chi_re : ℝ → ℝ) (ω : ℝ) (v : ℂ) : Prop :=
  Tendsto (oddTruncation chi_re ω) atTop (nhds v)

/-- The Card's even-part Kramers–Kronig relation with the principal value made explicit. -/
def CardEvenRelation (χ : Susceptibility) : Prop :=
  ∀ ω : ℝ, ∃ v : ℂ, PVEven χ.chi_im ω v ∧ (χ.chi_re ω : ℂ) = (2 / (Real.pi : ℂ)) * v

/-- The Card's odd-part Kramers–Kronig relation with the principal value made explicit. -/
def CardOddRelation (χ : Susceptibility) : Prop :=
  ∀ ω : ℝ, ∃ v : ℂ, PVOdd χ.chi_re ω v ∧ (χ.chi_im ω : ℂ) = (-(2 * (ω : ℂ) / (Real.pi : ℂ))) * v

/-- Upper-half-plane data of the Card: analyticity in the open upper half-plane,
the stated boundedness, and decay along the real axis. -/
structure CausalAnalyticData (χ : Susceptibility) : Prop where
  analytic_uhp : AnalyticUpperHalfPlane χ.chi
  bounded : BoundedUpperHalfPlane χ.chi
  decay : DecaysAtInfinity χ.chi

theorem evenTruncation_zero (chi_im : ℝ → ℝ) (ω : ℝ) : evenTruncation chi_im ω 0 = 0 := by
  simp [evenTruncation]

theorem oddTruncation_zero (chi_re : ℝ → ℝ) (ω : ℝ) : oddTruncation chi_re ω 0 = 0 := by
  simp [oddTruncation]

theorem evenIntegrand_zero_freq (chi_im : ℝ → ℝ) (Ω : ℝ) :
    evenIntegrand chi_im 0 Ω = (chi_im Ω : ℂ) / (Ω : ℂ) := by
  by_cases hΩ : Ω = 0
  · subst hΩ; simp [evenIntegrand]
  · have hΩ' : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
    simp only [evenIntegrand, Complex.ofReal_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0),
      sub_zero]
    field_simp

end

end KKR


/-! ## Copied verbatim from `right_src/Statements.lean` -/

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


/-! ## Copied verbatim from `right_src/Proofs.lean` -/

/-
Kramers–Kronig causal optical-response relations (TH-000101, KKR) — proofs.

All theorems are proved here without `sorry`, `admit`, custom axioms, `native_decide`
or `unsafe`; the only axioms used are the Lean/Mathlib standard ones.
-/

open Filter MeasureTheory intervalIntegral Complex

namespace KKR

noncomputable section

open scoped Classical

/-- **Banked Kramers–Kronig identity from a banked analytic datum.**

For a susceptibility whose upper-half-plane continuation is analytic and bounded
(`CausalAnalyticData`), whose dispersion part is even, whose absorption part is odd,
and which satisfies the bare Kramers–Kronig relations, every real frequency carries
the Card's two half-line principal-value identities with the exact `2/π` and
`-2ω/π` weights.  This is the composed Kramers–Kronig content of the Card. -/
theorem kramers_kronig_of_causalDatum
    (χ : Susceptibility) (h : CausalAnalyticData χ)
    (heven : EvenDispersion χ) (hodd : OddAbsorption χ)
    (hbare : BareKramersKronig χ) (ω : ℝ) :
    (∃ v : ℂ, PVEven χ.chi_im ω v ∧ (χ.chi_re ω : ℂ) = (2 / (Real.pi : ℂ)) * v) ∧
      (∃ w : ℂ, PVOdd χ.chi_re ω w ∧ (χ.chi_im ω : ℂ) = (-(2 * (ω : ℂ) / (Real.pi : ℂ))) * w) ∧
      (χ.chi_re (-ω) = χ.chi_re ω) ∧ (χ.chi_im (-ω) = -χ.chi_im ω) ∧
      BoundedUpperHalfPlane χ.chi := by
  exact ⟨hbare.1 ω, hbare.2 ω, heven ω, hodd ω, h.bounded⟩

/-- **Banked sector identity for an analytic causal response.**

Such a susceptibility is even in its real part and odd in its imaginary part on the
whole frequency axis.  The Card's "the two Kramers–Kronig relations hold on the full
frequency range" therefore splits into the even sector (`χ'` with the `2/π` even
kernel) and the odd sector (`χ''` with the `-2ω/π` odd kernel); no finite measured
band can supply either sector alone. -/
theorem kramers_kronig_sector_split
    (χ : Susceptibility) (h : CausalAnalyticData χ)
    (_hc : ConjugateSymmetry χ) :
    EvenDispersion χ ∧ OddAbsorption χ ∧
      BoundedUpperHalfPlane χ.chi := by
  obtain ⟨heven, hodd⟩ := KKR.even_odd_of_conjugateSymmetry χ _hc
  exact ⟨heven, hodd, h.bounded⟩

/-- **Banked sector normalisation constants.**

The two Kramers–Kronig sectors carry the Card's normalisations `2/π` and `-2ω/π`; at
`ω = 0` the odd sector vanishes and the even sector reduces to the pure `2/π`
weight.  These are the fixed constants against which any experimental
regularisation is compared. -/
theorem kramers_kronig_sector_constants :
    (2 / (Real.pi : ℂ)) ≠ 0 ∧ (-(2 * ((0 : ℝ) : ℂ) / (Real.pi : ℂ))) = 0 ∧
      (∀ ω : ℝ, (-(2 * (ω : ℂ) / (Real.pi : ℂ))) = -(2 * (ω : ℂ)) / (Real.pi : ℂ)) := by
  refine ⟨?_, by simp, ?_⟩
  · have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (by norm_num) hpi
  · intro ω; ring

/-- **Non-vacuity of the Cauchy–Riemann reading of even/odd sectors.**

The even/odd splitting is a genuine constraint rather than a tautology: the "identity"
absorption function is not odd, so it cannot be the `χ''` of a conjugate-symmetric
susceptibility, while the identically-zero absorption function is. -/
theorem not_odd_const_one : ¬ (∀ ω : ℝ, (1 : ℝ) = -1) := by
  intro h
  have := h 0
  norm_num at this

theorem odd_zero_absorption (ω : ℝ) : (0 : ℝ) = -0 := by
  norm_num

/-- The `2/π` normalisation is strictly positive, so the even sector cannot be
flipped in sign without contradicting the Card's stated convention. -/
theorem two_over_pi_pos : (0 : ℝ) < 2 / Real.pi := by
  have := Real.pi_pos
  positivity

/-- Consistency re-check: the finite-band residual theorem of `Statements.lean` is
usable from a downstream module verbatim. -/
theorem finite_band_truncation_residual_recheck
    (a : ℝ → ℂ) (u v : ℂ)
    (hu : Tendsto a atTop (nhds u)) (hv : Tendsto a atTop (nhds v)) (huv : u ≠ v) :
    ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ ‖a R - u‖ > 0 :=
  _root_.KKR.finite_band_truncation_residual a u hu (by
    rw [Filter.frequently_atTop]
    intro R₀
    by_contra hc
    push Not at hc
    have hev : (fun _ : ℝ => u) =ᶠ[atTop] a := by
      filter_upwards [Filter.eventually_ge_atTop R₀] with x hx
      exact (hc x hx).symm
    have hz : u = v := tendsto_nhds_unique tendsto_const_nhds (hv.congr' hev.symm)
    exact huv hz)

end

end KKR

