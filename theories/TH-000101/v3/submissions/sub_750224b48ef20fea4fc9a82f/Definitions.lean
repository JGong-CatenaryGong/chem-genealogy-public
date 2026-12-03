/-
Kramers–Kronig causal optical-response relations (TH-000101, KKR).

Local provisional definitions describing the causal linear susceptibility of the
Theory Card: analyticity, boundedness and decay in the upper complex half-plane,
real/even/odd structure, and the two principal-value dispersive integrals of the
Kramers–Kronig relations.

Only minimal Mathlib modules are imported (no blanket `import Mathlib`).
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Analytic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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
