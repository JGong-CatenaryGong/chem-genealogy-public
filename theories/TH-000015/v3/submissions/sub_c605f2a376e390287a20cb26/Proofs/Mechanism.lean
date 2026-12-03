/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Rapid-equilibrium mechanism proof module / 快速平衡机制证明模块.

  This module derives the competitive-inhibition rate law from the declared
  rapid-equilibrium single-site mechanism:

  * `E + S ⇌ ES` with dissociation constant `K_s` (kernel
    `PreEquilibriumApprox` carried by `substrateBinding`);
  * `E + I ⇌ EI` with dissociation constant `K_i` (kernel
    `PreEquilibriumApprox` carried by `inhibitorBinding`);
  * the inhibitor competes with the substrate for the same free enzyme, so
    no ternary `ESI` complex appears;
  * enzyme conservation normalizes the three fractions to one;
  * the product-formation rate is `v = V_max · [ES]/E_T`.

  The resulting rate is exactly the card's law with `α = 1 + I/K_i`:
  `v = V_max S/(α K_s + S)`.  In particular the inhibitor raises the apparent
  Michaelis constant `K_s(1 + I/K_i)` while leaving the substrate asymptote
  `V_max` unchanged.

  Every modelling assumption is an explicit field of `RapidEquilibrium` or an
  explicit hypothesis of the theorem; nothing is hidden in a typeclass.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic

namespace COMP

namespace RapidEquilibrium

variable (M : RapidEquilibrium)

/-! ## Positivity of the derived parameters -/

/-- The substrate dissociation constant `K_s` is positive. -/
theorem Ks_pos : 0 < M.Ks :=
  M.substrateBinding.K_eq_pos

/-- The inhibitor dissociation constant `K_i` is positive. -/
theorem Ki_pos : 0 < M.Ki :=
  M.inhibitorBinding.K_eq_pos

/-- The rapid-equilibrium apparent factor `α = 1 + I/K_i` is positive. -/
theorem alpha_pos : 0 < M.alpha := by
  unfold alpha alphaOfInhibitor
  have hI : 0 ≤ M.I / M.Ki := div_nonneg M.I_nonneg (le_of_lt M.Ki_pos)
  linarith

/-- For a positive inhibitor concentration the apparent factor `α` is
strictly greater than one. -/
theorem one_lt_alpha (hI : 0 < M.I) : 1 < M.alpha := by
  unfold alpha alphaOfInhibitor
  have hI' : 0 < M.I / M.Ki := div_pos hI M.Ki_pos
  linarith

/-- The equilibrium denominator `D(S)` is positive for nonnegative substrate
concentration. -/
theorem D_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.D S := by
  unfold D
  have h1 : 0 ≤ S / M.Ks := div_nonneg hS (le_of_lt M.Ks_pos)
  have h2 : 0 ≤ M.I / M.Ki := div_nonneg M.I_nonneg (le_of_lt M.Ki_pos)
  linarith

/-! ## Enzyme conservation in fractions -/

/-- The free-enzyme, ES and EI fractions sum to one: the single-site
competitive mechanism conserves total enzyme. -/
theorem fraction_sum {S : ℝ} (hS : 0 ≤ S) :
    M.freeFraction S + M.esFraction S + M.eiFraction S = 1 := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  unfold freeFraction esFraction eiFraction
  rw [← add_div, ← add_div]
  rw [show 1 + S / M.Ks + M.I / M.Ki = M.D S from rfl]
  exact div_self hD

/-! ## The mechanism rate is the competitive-inhibition rate law -/

/-- The rapid-equilibrium product-formation rate is exactly the
competitive-inhibition law with `α = 1 + I/K_i`. -/
theorem rate_eq_competitiveRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = competitiveRate M.Vmax M.Ks S M.alpha := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  have hden : M.alpha * M.Ks + S ≠ 0 := by
    have h : 0 < M.alpha * M.Ks + S :=
      add_pos_of_pos_of_nonneg (mul_pos M.alpha_pos M.Ks_pos) hS
    exact ne_of_gt h
  unfold rate esFraction D alpha alphaOfInhibitor competitiveRate
  field_simp [ne_of_gt M.Ks_pos, ne_of_gt M.Ki_pos, hD, hden]
  ring

/-- The rapid-equilibrium mechanism rate is the mixed-inhibition law at
`β = 1`. -/
theorem rate_eq_mixedRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = mixedRate M.Vmax M.Ks S M.alpha 1 := by
  rw [M.rate_eq_competitiveRate S hS, competitiveRate_eq_mixedRate]

/-- The mechanism rate is the Michaelis–Menten law with apparent maximum
velocity `V_max` and apparent Michaelis constant `α K_s`. -/
theorem rate_eq_mmRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = mmRate (apparentVmax M.Vmax 1) (apparentKm M.Ks M.alpha 1) S := by
  rw [M.rate_eq_competitiveRate S hS, competitiveRate_eq_mmRate]

/-- The mechanism apparent Michaelis constant is `K_s (1 + I/K_i)`. -/
theorem apparentKm_eq :
    apparentKm M.Ks M.alpha 1 = M.Ks * (1 + M.I / M.Ki) := by
  unfold apparentKm alpha alphaOfInhibitor
  rw [div_one]
  ring

/-- A positive inhibitor concentration strictly raises the apparent
Michaelis constant above the uninhibited `K_s`. -/
theorem apparentKm_gt_Ks (hI : 0 < M.I) :
    M.Ks < apparentKm M.Ks M.alpha 1 := by
  unfold apparentKm
  rw [div_one]
  exact lt_mul_of_one_lt_left M.Ks_pos (M.one_lt_alpha hI)

/-! ## Range, monotonicity and asymptote -/

/-- The mechanism rate is strictly positive for positive substrate
concentration. -/
theorem rate_pos {S : ℝ} (hS : 0 < S) : 0 < M.rate S :=
  by
    rw [M.rate_eq_competitiveRate S (le_of_lt hS)]
    exact competitiveRate_pos M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate stays strictly below `V_max` at finite positive
substrate concentration. -/
theorem rate_lt_Vmax {S : ℝ} (hS : 0 < S) : M.rate S < M.Vmax := by
  rw [M.rate_eq_competitiveRate S (le_of_lt hS)]
  exact competitiveRate_lt_maxVelocity M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate tends to the same maximum velocity `V_max` as
`S → ∞`, independently of the inhibitor concentration. -/
theorem rate_tendsto :
    Filter.Tendsto (fun S => M.rate S) Filter.atTop (nhds M.Vmax) := by
  have hev : (fun S => M.rate S) =ᶠ[Filter.atTop]
      (fun S => competitiveRate M.Vmax M.Ks S M.alpha) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    exact M.rate_eq_competitiveRate S hS
  exact Filter.Tendsto.congr' hev.symm (competitiveRate_tendsto M.Vmax M.Ks M.alpha)

/-- With a positive inhibitor concentration the mechanism rate is strictly
below the uninhibited Michaelis–Menten rate at the same substrate
concentration. -/
theorem rate_lt_uninhibited {S : ℝ} (hS : 0 < S) (hI : 0 < M.I) :
    M.rate S < mmRate M.Vmax M.Ks S := by
  rw [M.rate_eq_competitiveRate S (le_of_lt hS), ← competitiveRate_one_eq_mmRate]
  exact competitiveRate_strictAnti_alpha M.Vmax_pos M.Ks_pos hS zero_lt_one
    (M.one_lt_alpha hI)

/-! ## Kernel-interface projection -/

/-- The mechanism rate law packaged through `ChemLean.Kernel.RateLaw`
evaluates to `M.rate`. -/
theorem rateLaw_rate (S : ℝ) : M.rateLaw.rate S = M.rate S := rfl

end RapidEquilibrium

end COMP
