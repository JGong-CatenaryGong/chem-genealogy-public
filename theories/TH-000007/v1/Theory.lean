/-
  M1 formal core for Kramers friction-controlled kinetics.

  The continuous prefactors use `Real.pi` and `Real.exp`.  The card
  `audit/theory-cards/Kramers.json` fixes the force-noise convention
  `<eta(t)eta(t')> = 2 m gamma k_B T delta(t-t')`, the gamma versus xi
  distinction, and the regime domains.  No single global interpolation is
  asserted.

  The M1 additions keep the asymptotic algebra scoped to its declared
  regimes:

  * changing `gamma -> c*gamma` scales the high-friction rate by `1/c` and the
    low-friction rate by `c`, so the two branches have opposite friction
    scaling;
  * the ratios to the TST plateau are exactly `omega_b/gamma` (high friction)
    and `gamma*beta*I` (low friction), so each valid regime gives a rate below
    the TST plateau under its own inequality;
  * the `gamma = 2` and `gamma = 1` comparisons remain explicitly
    out-of-regime algebraic contrasts, not physical witnesses.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CompChemGenealogy.Theories.Kramers

/-- Markovian underdamped Kramers model in the force-noise convention
`m x'' = -V'(x) - m gamma x' + eta` with
`<eta(t)eta(t')> = 2 m gamma k_B T delta(t-t')`.  `gamma` is a damping rate
(inverse time); the friction coefficient is `m * gamma`. -/
structure Params where
  m : ℝ
  gamma : ℝ
  omega0 : ℝ
  omegab : ℝ
  Eb : ℝ
  beta : ℝ
  m_pos : 0 < m
  gamma_pos : 0 < gamma
  omega0_pos : 0 < omega0
  omegab_pos : 0 < omegab
  Eb_pos : 0 < Eb
  beta_pos : 0 < beta

/-- Damping rate from a friction coefficient `xi` (mass/time) and mass `m`. -/
noncomputable def gammaOfXi (m xi : ℝ) : ℝ := xi / m

/-- Friction coefficient (mass/time) from a damping rate `gamma` and mass `m`. -/
noncomputable def xiOfGamma (m gamma : ℝ) : ℝ := m * gamma

/-- The prefactor of the high-friction (Smoluchowski) Kramers rate. -/
noncomputable def highFrictionPrefactor (omega0 omegab gamma : ℝ) : ℝ :=
  omega0 * omegab / (2 * Real.pi * gamma)

/-- High-friction (spatial-diffusion) Kramers rate. -/
noncomputable def highFrictionRate (p : Params) : ℝ :=
  highFrictionPrefactor p.omega0 p.omegab p.gamma * Real.exp (-(p.beta * p.Eb))

/-- Low-friction (energy-diffusion) Kramers rate.  `I` is the action at the
barrier energy `I(Eb)`; it is not a universal constant. -/
noncomputable def lowFrictionRate (p : Params) (I : ℝ) : ℝ :=
  p.gamma * p.beta * I * (p.omega0 / (2 * Real.pi)) * Real.exp (-(p.beta * p.Eb))

/-- TST plateau reference `(omega_0/(2 pi)) exp(-beta Eb)`. -/
noncomputable def tstPlateauRate (p : Params) : ℝ :=
  p.omega0 / (2 * Real.pi) * Real.exp (-(p.beta * p.Eb))

/-- Conversion of the high-friction prefactor to the friction-coefficient
convention `xi = m gamma`. -/
theorem highFrictionPrefactor_xi (m xi omega0 omegab : ℝ)
    (hm : m ≠ 0) (hxi : xi ≠ 0) :
    highFrictionPrefactor omega0 omegab (gammaOfXi m xi) =
      m * omega0 * omegab / (2 * Real.pi * xi) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold highFrictionPrefactor gammaOfXi
  field_simp [hm, hxi, hpi]
  ring

theorem highFrictionRate_pos (p : Params) : 0 < highFrictionRate p := by
  unfold highFrictionRate highFrictionPrefactor
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < 2 * Real.pi * p.gamma := mul_pos hpi p.gamma_pos
  exact mul_pos (div_pos (mul_pos p.omega0_pos p.omegab_pos) hden) (Real.exp_pos _)

theorem lowFrictionRate_pos (p : Params) (I : ℝ) (hI : 0 < I) :
    0 < lowFrictionRate p I := by
  unfold lowFrictionRate
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hw : 0 < p.omega0 / (2 * Real.pi) := div_pos p.omega0_pos hpi
  have hleft : 0 < p.gamma * p.beta * I :=
    mul_pos (mul_pos p.gamma_pos p.beta_pos) hI
  have hpre : 0 < p.gamma * p.beta * I * (p.omega0 / (2 * Real.pi)) :=
    mul_pos hleft hw
  exact mul_pos hpre (Real.exp_pos _)

theorem tstPlateauRate_pos (p : Params) : 0 < tstPlateauRate p := by
  unfold tstPlateauRate
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact mul_pos (div_pos p.omega0_pos hpi) (Real.exp_pos _)

/-- Dimensionless friction ratio `gamma/omega_b`. -/
noncomputable def frictionRatio (p : Params) : ℝ := p.gamma / p.omegab

/-- Dimensionless barrier group `beta * Eb`. -/
def barrierGroup (p : Params) : ℝ := p.beta * p.Eb

/-- Energy-diffusion group `gamma * I(Eb) * beta` (equal to
`gamma I(Eb)/(k_B T)` when `beta = 1/(k_B T)`). -/
def energyDiffusionGroup (p : Params) (I : ℝ) : ℝ := p.gamma * I * p.beta

/-- Regime tags.  A tag records which asymptotic statement is being used; it is
not a theorem that one global formula covers all friction values. -/
inductive Regime where
  | highFriction
  | turnover
  | lowFriction
  deriving DecidableEq, Repr

/-- Declared high-friction regime: strong damping and a high barrier. -/
def InHighRegime (p : Params) : Prop :=
  p.omegab < p.gamma ∧ 1 < p.beta * p.Eb

/-- Declared low-friction regime: weak damping, a high barrier, and a small
energy-diffusion group. -/
def InLowRegime (p : Params) (I : ℝ) : Prop :=
  p.gamma < p.omegab ∧ 1 < p.beta * p.Eb ∧ p.gamma * p.beta * I < 1

/-- A valid high-barrier/high-friction example: `gamma/omega_b = 100`,
`beta Eb = 10`. -/
noncomputable def highRegimeExample : Params where
  m := 1
  gamma := 100
  omega0 := 1
  omegab := 1
  Eb := 10
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- A valid low-friction example: `gamma/omega_b = 1/100`, `beta Eb = 10`,
`gamma I beta = 1/100` for `I = 1`. -/
noncomputable def lowRegimeExample : Params where
  m := 1
  gamma := 1 / 100
  omega0 := 1
  omegab := 1
  Eb := 10
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

theorem highRegimeExample_valid :
    1 < frictionRatio highRegimeExample ∧ 1 < barrierGroup highRegimeExample := by
  constructor <;> norm_num [frictionRatio, barrierGroup, highRegimeExample]

theorem lowRegimeExample_valid :
    frictionRatio lowRegimeExample < 1 ∧ 1 < barrierGroup lowRegimeExample ∧
      energyDiffusionGroup lowRegimeExample 1 < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [frictionRatio, lowRegimeExample]
  · norm_num [barrierGroup, lowRegimeExample]
  · norm_num [energyDiffusionGroup, lowRegimeExample]

theorem highRegimeExample_in : InHighRegime highRegimeExample := by
  constructor <;> norm_num [highRegimeExample]

theorem lowRegimeExample_in : InLowRegime lowRegimeExample 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [lowRegimeExample]

/-! ## Friction scaling in each asymptotic branch

`withGamma p c` multiplies the damping rate by `c > 0`, holding all other
parameters fixed.  The two branches scale in opposite directions. -/

/-- Change the damping rate to `c*gamma` with `c > 0`. -/
noncomputable def withGamma (p : Params) (c : ℝ) (hc : 0 < c) : Params where
  m := p.m
  gamma := c * p.gamma
  omega0 := p.omega0
  omegab := p.omegab
  Eb := p.Eb
  beta := p.beta
  m_pos := p.m_pos
  gamma_pos := mul_pos hc p.gamma_pos
  omega0_pos := p.omega0_pos
  omegab_pos := p.omegab_pos
  Eb_pos := p.Eb_pos
  beta_pos := p.beta_pos

/-- High-friction scaling: `c*k_high(c*gamma) = k_high(gamma)`. -/
theorem highFrictionRate_withGamma (p : Params) (c : ℝ) (hc : 0 < c) :
    c * highFrictionRate (withGamma p c hc) = highFrictionRate p := by
  unfold highFrictionRate highFrictionPrefactor withGamma
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg : p.gamma ≠ 0 := ne_of_gt p.gamma_pos
  have hc0 : c ≠ 0 := ne_of_gt hc
  field_simp
  ring

/-- Low-friction scaling: `k_low(c*gamma) = c*k_low(gamma)`. -/
theorem lowFrictionRate_withGamma (p : Params) (I c : ℝ) (hc : 0 < c) :
    lowFrictionRate (withGamma p c hc) I = c * lowFrictionRate p I := by
  unfold lowFrictionRate withGamma
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The high-friction rate is strictly decreasing in `gamma`. -/
theorem highFrictionRate_antitone_gamma (p : Params) (c : ℝ) (hc : 1 < c) :
    highFrictionRate (withGamma p c (lt_trans zero_lt_one hc)) < highFrictionRate p := by
  have h := highFrictionRate_withGamma p c (lt_trans zero_lt_one hc)
  have hpos : 0 < highFrictionRate (withGamma p c (lt_trans zero_lt_one hc)) :=
    highFrictionRate_pos _
  nlinarith

/-- The low-friction rate is strictly increasing in `gamma` at positive
action. -/
theorem lowFrictionRate_strictMono_gamma (p : Params) (I : ℝ) (hI : 0 < I)
    (c : ℝ) (hc : 1 < c) :
    lowFrictionRate p I < lowFrictionRate (withGamma p c (lt_trans zero_lt_one hc)) I := by
  have h := lowFrictionRate_withGamma p I c (lt_trans zero_lt_one hc)
  have hpos : 0 < lowFrictionRate p I := lowFrictionRate_pos p I hI
  nlinarith

/-! ## Ratios to the TST plateau

These are exact algebraic identities.  They acquire a physical reading only
inside the declared regime inequalities. -/

/-- High-friction ratio: `k_high / k_TST = omega_b/gamma`. -/
theorem highFrictionRate_eq_ratio_mul_tst (p : Params) :
    highFrictionRate p = (p.omegab / p.gamma) * tstPlateauRate p := by
  unfold highFrictionRate highFrictionPrefactor tstPlateauRate
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg : p.gamma ≠ 0 := ne_of_gt p.gamma_pos
  field_simp
  ring

/-- Low-friction ratio: `k_low / k_TST = gamma*beta*I`. -/
theorem lowFrictionRate_eq_ratio_mul_tst (p : Params) (I : ℝ) :
    lowFrictionRate p I = (p.gamma * p.beta * I) * tstPlateauRate p := by
  unfold lowFrictionRate tstPlateauRate
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- In the high-friction regime the high-friction rate is below the TST
plateau. -/
theorem highFrictionRate_lt_tst_of_gamma (p : Params) (h : p.omegab < p.gamma) :
    highFrictionRate p < tstPlateauRate p := by
  have hk := highFrictionRate_eq_ratio_mul_tst p
  have hr : p.omegab / p.gamma < 1 := (div_lt_one p.gamma_pos).mpr h
  have hp := tstPlateauRate_pos p
  nlinarith

/-- In the low-friction regime with small energy-diffusion group the
low-friction rate is below the TST plateau. -/
theorem lowFrictionRate_lt_tst_of_group (p : Params) (I : ℝ)
    (h : p.gamma * p.beta * I < 1) :
    lowFrictionRate p I < tstPlateauRate p := by
  have hk := lowFrictionRate_eq_ratio_mul_tst p I
  have hp := tstPlateauRate_pos p
  nlinarith

theorem highFrictionRate_lt_tst_of_regime (p : Params) (h : InHighRegime p) :
    highFrictionRate p < tstPlateauRate p :=
  highFrictionRate_lt_tst_of_gamma p h.1

theorem lowFrictionRate_lt_tst_of_regime (p : Params) (I : ℝ) (h : InLowRegime p I) :
    lowFrictionRate p I < tstPlateauRate p :=
  lowFrictionRate_lt_tst_of_group p I h.2.2

/-- Concrete valid high-friction regime inequality. -/
theorem highRegimeExample_lt_tst :
    highFrictionRate highRegimeExample < tstPlateauRate highRegimeExample :=
  highFrictionRate_lt_tst_of_regime highRegimeExample highRegimeExample_in

/-- Concrete valid low-friction regime inequality. -/
theorem lowRegimeExample_lt_tst :
    lowFrictionRate lowRegimeExample 1 < tstPlateauRate lowRegimeExample :=
  lowFrictionRate_lt_tst_of_regime lowRegimeExample 1 lowRegimeExample_in

/-! ## Explicitly algebraic comparisons

The following points are outside both asymptotic regimes.  They show that the
two formulas are different functions of `gamma`; they are not physical
non-vacuity witnesses for either formula. -/

/-- An out-of-regime algebraic contrast: at `gamma = 2`, `omega_b = 1`,
`I = 1`, `beta Eb = 1`, neither asymptotic domain is satisfied.  The point is
used only to show the two formulas are algebraically distinct. -/
def contrastExample : Params where
  m := 1
  gamma := 2
  omega0 := 1
  omegab := 1
  Eb := 1
  beta := 1
  m_pos := by norm_num
  gamma_pos := by norm_num
  omega0_pos := by norm_num
  omegab_pos := by norm_num
  Eb_pos := by norm_num
  beta_pos := by norm_num

/-- Algebraic ratio identity between the two asymptotic formulas. -/
theorem lowFrictionRate_eq_ratio_mul_high (p : Params) (I : ℝ) :
    lowFrictionRate p I =
      (p.gamma ^ 2 * p.beta * I / p.omegab) * highFrictionRate p := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg : p.gamma ≠ 0 := ne_of_gt p.gamma_pos
  have hwb : p.omegab ≠ 0 := ne_of_gt p.omegab_pos
  unfold lowFrictionRate highFrictionRate highFrictionPrefactor
  field_simp [hpi, hg, hwb]
  ring

theorem contrast_ratio :
    contrastExample.gamma ^ 2 * contrastExample.beta * 1 / contrastExample.omegab = 4 := by
  norm_num [contrastExample]

theorem lowFrictionRate_contrast_eq_four_high :
    lowFrictionRate contrastExample 1 = 4 * highFrictionRate contrastExample := by
  rw [lowFrictionRate_eq_ratio_mul_high, contrast_ratio]

/-- The high- and low-friction formulas are not the same function, shown at an
explicitly out-of-regime algebraic point.  This is not a physical witness. -/
theorem highFrictionRate_ne_lowFrictionRate :
    highFrictionRate contrastExample ≠ lowFrictionRate contrastExample 1 := by
  have hpos : 0 < highFrictionRate contrastExample := highFrictionRate_pos _
  have h4 : lowFrictionRate contrastExample 1 = 4 * highFrictionRate contrastExample :=
    lowFrictionRate_contrast_eq_four_high
  intro h
  have hEq : 4 * highFrictionRate contrastExample = highFrictionRate contrastExample := by
    rw [← h4, h]
  nlinarith

end CompChemGenealogy.Theories.Kramers
