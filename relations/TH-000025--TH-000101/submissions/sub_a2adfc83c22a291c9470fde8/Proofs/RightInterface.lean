/-
  Verbatim copy of the TH-000101 (Kramers–Kronig) interface definitions used by this
  relation / TH-000101（Kramers–Kronig 因果光学响应）接口定义的逐字副本。

  Only the declarations referenced by the bridge are copied, with their exact bodies.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

export Filter (Tendsto atTop)

noncomputable section

namespace KKR

/-- The linear optical susceptibility `χ(ω) = χ'(ω) + i χ''(ω)`. -/
structure Susceptibility where
  chi : ℂ → ℂ
  chi_re : ℝ → ℝ
  chi_im : ℝ → ℝ
  /-- The Card's decomposition `χ(ω) = χ'(ω) + i χ''(ω)` on real frequencies. -/
  chi_ofReal : ∀ ω : ℝ, chi (ω : ℂ) = (chi_re ω : ℂ) + Complex.I * (chi_im ω : ℂ)

/-- Even-part Kramers–Kronig integrand `Ω χ''(Ω) / (Ω² - ω²)`. -/
def evenIntegrand (chi_im : ℝ → ℝ) (ω Ω : ℝ) : ℂ :=
  (Ω : ℂ) * (chi_im Ω : ℂ) / ((Ω : ℂ) ^ 2 - (ω : ℂ) ^ 2)

/-- Odd-part Kramers–Kronig integrand `χ'(Ω) / (Ω² - ω²)`. -/
def oddIntegrand (chi_re : ℝ → ℝ) (ω Ω : ℝ) : ℂ :=
  (chi_re Ω : ℂ) / ((Ω : ℂ) ^ 2 - (ω : ℂ) ^ 2)

/-- Finite-band truncated even-part integral over `[0, R]`. -/
def evenTruncation (chi_im : ℝ → ℝ) (ω R : ℝ) : ℂ :=
  ∫ Ω in (0 : ℝ)..R, evenIntegrand chi_im ω Ω

/-- Finite-band truncated odd-part integral over `[0, R]`. -/
def oddTruncation (chi_re : ℝ → ℝ) (ω R : ℝ) : ℂ :=
  ∫ Ω in (0 : ℝ)..R, oddIntegrand chi_re ω Ω

/-- Half-line principal value of the even-part integral, with the truncation
convention `R → ∞` carried explicitly. -/
def PVEven (chi_im : ℝ → ℝ) (ω : ℝ) (v : ℂ) : Prop :=
  Tendsto (evenTruncation chi_im ω) atTop (nhds v)

/-- Half-line principal value of the odd-part integral, with the truncation
convention `R → ∞` carried explicitly. -/
def PVOdd (chi_re : ℝ → ℝ) (ω : ℝ) (v : ℂ) : Prop :=
  Tendsto (oddTruncation chi_re ω) atTop (nhds v)

/-- The Card's even-part Kramers–Kronig relation with the principal value explicit. -/
def CardEvenRelation (χ : Susceptibility) : Prop :=
  ∀ ω : ℝ, ∃ v : ℂ, PVEven χ.chi_im ω v ∧ (χ.chi_re ω : ℂ) = (2 / (Real.pi : ℂ)) * v

/-- The Card's odd-part Kramers–Kronig relation with the principal value explicit. -/
def CardOddRelation (χ : Susceptibility) : Prop :=
  ∀ ω : ℝ, ∃ v : ℂ, PVOdd χ.chi_re ω v ∧ (χ.chi_im ω : ℂ) = (-(2 * (ω : ℂ) / (Real.pi : ℂ))) * v

end KKR

end
