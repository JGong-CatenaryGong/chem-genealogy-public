import Definitions

/-!
# FIRSTORDER — statements
-/

namespace FIRSTORDER

/-- The exponential trajectory solves the first-order rate law. -/
def odeStatement (C0 k : ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt (conc C0 k) (-(k * conc C0 k t)) t

/-- Initial condition `C(0) = C₀`. -/
def initialStatement (C0 k : ℝ) : Prop := conc C0 k 0 = C0

/-- Logarithmic law `ln[C(t)/C₀] = -kt`. -/
def logLawStatement (C0 k : ℝ) : Prop :=
  C0 ≠ 0 → ∀ t : ℝ, Real.log (conc C0 k t / C0) = -(k * t)

/-- The half-life is `ln 2 / k`, matching the kernel convention. -/
def halfLifeStatement (k : ℝ) : Prop :=
  halfLife k = Real.log 2 / k ∧ (0 < k → 0 < halfLife k)

/-- Half-life shift law: from any start `t₀`, one half-life halves the concentration. -/
def halfLifeShiftStatement (C0 k : ℝ) : Prop :=
  0 < k → C0 ≠ 0 → ∀ t0 : ℝ, conc C0 k (t0 + halfLife k) = conc C0 k t0 / 2

/-- The decay ratio over one half-life is `1/2` for every initial concentration. -/
def halfLifeUniversalityStatement (k : ℝ) : Prop :=
  0 < k → ∀ C0 : ℝ, C0 ≠ 0 → ∀ t0 : ℝ,
    (conc C0 k (t0 + halfLife k)) / (conc C0 k t0) = 1 / 2

/-- Uniqueness: any differentiable `f` obeying the same law and initial value is `conc`. -/
def uniquenessStatement (C0 k : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, (∀ t, HasDerivAt f (-(k * f t)) t) → f 0 = C0 →
    ∀ t : ℝ, f t = conc C0 k t

/-- Mean exponential residence time is `1/k`. -/
def meanResidenceStatement (k : ℝ) : Prop :=
  0 < k → meanResidenceIntegral k = 1 / k

/-- At the mean residence time the surviving fraction is `e⁻¹`. -/
def survivalAtMeanStatement (C0 k : ℝ) : Prop :=
  0 < k → conc C0 k (meanResidence k) = C0 * Real.exp (-1)

/-- Concentration dimension is `mol·m⁻³`. -/
def concentrationDimStatement : Prop :=
  concentrationDimension =
    ChemLean.Kernel.Dimension.amount + ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.length (-3)

/-- Composite of the card's main claims. -/
def Result (C0 k : ℝ) : Prop :=
  0 < k → C0 ≠ 0 →
    odeStatement C0 k ∧ initialStatement C0 k ∧ logLawStatement C0 k ∧
    halfLifeStatement k ∧ halfLifeShiftStatement C0 k ∧
    halfLifeUniversalityStatement k ∧ uniquenessStatement C0 k ∧
    meanResidenceStatement k

end FIRSTORDER
