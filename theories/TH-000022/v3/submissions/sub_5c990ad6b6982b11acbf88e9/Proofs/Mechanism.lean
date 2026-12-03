/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Rapid-equilibrium mechanism proof module / 快速平衡机制证明模块.

  This module derives the uncompetitive-inhibition rate law from the declared
  rapid-equilibrium single-site mechanism:

  * `E + S ⇌ ES` with dissociation constant `K_s` (kernel
    `PreEquilibriumApprox` carried by `substrateBinding`);
  * `ES + I ⇌ ESI` with dissociation constant `K_i` (kernel
    `PreEquilibriumApprox` carried by `inhibitorBinding`);
  * the inhibitor binds only the ES complex, so no `E + I` competitive branch
    and no free-enzyme inhibitor complex appear;
  * enzyme conservation normalizes the three fractions to one;
  * the product-formation rate is `v = V_max · [ES]/E_T`.

  The resulting rate is exactly the card's law with `α = 1 + I/K_i`:
  `v = V_max S/(K_s + α S)`.  In particular both the apparent maximum
  velocity `V_max/α` and the apparent Michaelis constant `K_s/α` are lowered
  by the same factor `α`, while the substrate asymptote is `V_max/α`.

  Every modelling assumption is an explicit field of `RapidEquilibrium` or an
  explicit hypothesis of the theorem; nothing is hidden in a typeclass.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic

namespace UNCOMP

namespace RapidEquilibrium

variable (M : RapidEquilibrium)

/-! ## Positivity of the derived parameters -/

/-- The substrate dissociation constant `K_s` is positive. -/
theorem Ks_pos : 0 < M.Ks :=
  M.substrateBinding.K_eq_pos

/-- The inhibitor dissociation constant `K_i` is positive. -/
theorem Ki_pos : 0 < M.Ki :=
  M.inhibitorBinding.K_eq_pos

/-- The rapid-equilibrium uncompetitive factor `α = 1 + I/K_i` is positive. -/
theorem alpha_pos : 0 < M.alpha := by
  unfold alpha
  have hI : 0 ≤ M.I / M.Ki := div_nonneg M.I_nonneg (le_of_lt M.Ki_pos)
  linarith

/-- For a positive inhibitor concentration the uncompetitive factor `α` is
strictly greater than one. -/
theorem one_lt_alpha (hI : 0 < M.I) : 1 < M.alpha := by
  unfold alpha
  have hI' : 0 < M.I / M.Ki := div_pos hI M.Ki_pos
  linarith

/-- The equilibrium denominator `D(S)` is positive for nonnegative substrate
concentration. -/
theorem D_pos {S : ℝ} (hS : 0 ≤ S) : 0 < M.D S := by
  have hKS : 0 < M.Ks + S := add_pos_of_pos_of_nonneg M.Ks_pos hS
  have hESI : 0 ≤ S * (M.I / M.Ki) :=
    mul_nonneg hS (div_nonneg M.I_nonneg (le_of_lt M.Ki_pos))
  unfold D
  exact add_pos_of_pos_of_nonneg hKS hESI

/-- The denominator can be written through the uncompetitive factor:
`D(S) = K_s + α S`. -/
theorem D_eq (S : ℝ) : M.D S = M.Ks + M.alpha * S := by
  unfold D alpha
  ring

/-! ## Enzyme conservation in fractions -/

/-- The free-enzyme, ES and ESI fractions sum to one: the single-site
uncompetitive mechanism conserves total enzyme. -/
theorem fraction_sum {S : ℝ} (hS : 0 ≤ S) :
    M.freeFraction S + M.esFraction S + M.esiFraction S = 1 := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  unfold freeFraction esFraction esiFraction
  rw [← add_div, ← add_div]
  rw [show M.Ks + S + S * (M.I / M.Ki) = M.D S from rfl]
  exact div_self hD

/-! ## The mechanism rate is the uncompetitive rate law -/

/-- The rapid-equilibrium product-formation rate is exactly the
uncompetitive-inhibition law with `α = 1 + I/K_i`. -/
theorem rate_eq_uncompetitiveRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = uncompetitiveRate M.Vmax M.Ks S M.alpha := by
  have hD : M.D S ≠ 0 := ne_of_gt (M.D_pos hS)
  unfold rate esFraction uncompetitiveRate
  rw [M.D_eq S]
  field_simp [hD]

/-- The rapid-equilibrium mechanism rate is the mixed-inhibition law with
free-enzyme factor `1` and ES factor `α`. -/
theorem rate_eq_mixedRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S = mixedRate M.Vmax M.Ks S 1 M.alpha := by
  rw [M.rate_eq_uncompetitiveRate S hS, uncompetitiveRate_eq_mixedRate]

/-- The mechanism rate is the Michaelis–Menten law with apparent maximum
velocity `V_max/α` and apparent Michaelis constant `K_s/α`. -/
theorem rate_eq_mmRate (S : ℝ) (hS : 0 ≤ S) :
    M.rate S =
      mmRate (apparentVmax M.Vmax M.alpha) (apparentKm M.Ks 1 M.alpha) S := by
  rw [M.rate_eq_uncompetitiveRate S hS,
    uncompetitiveRate_eq_mmRate M.Vmax M.Ks S M.alpha (ne_of_gt M.alpha_pos)]

/-- The mechanism's apparent parameter pair is `(V_max/α, K_s/α)`. -/
theorem apparentParameters_eq :
    apparentVmax M.Vmax M.alpha = M.Vmax / M.alpha ∧
      apparentKm M.Ks 1 M.alpha = M.Ks / M.alpha := by
  constructor
  · exact apparentVmax_eq M.Vmax M.alpha
  · exact apparentKm_eq M.Ks M.alpha

/-- A positive inhibitor concentration strictly lowers the apparent maximum
velocity below `V_max`. -/
theorem apparentVmax_lt_Vmax (hI : 0 < M.I) :
    apparentVmax M.Vmax M.alpha < M.Vmax :=
  apparentVmax_lt_V_of_one_lt M.Vmax_pos (M.one_lt_alpha hI)

/-- A positive inhibitor concentration strictly lowers the apparent Michaelis
constant below `K_s`. -/
theorem apparentKm_lt_Ks (hI : 0 < M.I) :
    apparentKm M.Ks 1 M.alpha < M.Ks :=
  apparentKm_lt_K_of_one_lt M.Ks_pos (M.one_lt_alpha hI)

/-! ## Range, monotonicity and asymptote -/

/-- The mechanism rate is strictly positive for positive substrate
concentration. -/
theorem rate_pos {S : ℝ} (hS : 0 < S) : 0 < M.rate S := by
  rw [M.rate_eq_uncompetitiveRate S (le_of_lt hS)]
  exact uncompetitiveRate_pos M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate stays strictly below its apparent maximum velocity at
finite positive substrate concentration. -/
theorem rate_lt_apparentVmax {S : ℝ} (hS : 0 < S) :
    M.rate S < apparentVmax M.Vmax M.alpha := by
  rw [M.rate_eq_uncompetitiveRate S (le_of_lt hS)]
  exact uncompetitiveRate_lt_apparentVmax M.Vmax_pos M.Ks_pos hS M.alpha_pos

/-- The mechanism rate tends to its apparent maximum velocity `V_max/α` as
`S → ∞`. -/
theorem rate_tendsto :
    Filter.Tendsto (fun S => M.rate S) Filter.atTop
      (nhds (apparentVmax M.Vmax M.alpha)) := by
  have hev : (fun S => M.rate S) =ᶠ[Filter.atTop]
      (fun S => uncompetitiveRate M.Vmax M.Ks S M.alpha) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with S hS
    exact M.rate_eq_uncompetitiveRate S hS
  exact Filter.Tendsto.congr' hev.symm
    (uncompetitiveRate_tendsto M.Vmax M.Ks M.alpha (ne_of_gt M.alpha_pos))

/-- With a positive inhibitor concentration the mechanism rate is strictly
below the uninhibited Michaelis–Menten rate at the same substrate
concentration. -/
theorem rate_lt_uninhibited {S : ℝ} (hS : 0 < S) (hI : 0 < M.I) :
    M.rate S < mmRate M.Vmax M.Ks S := by
  rw [M.rate_eq_uncompetitiveRate S (le_of_lt hS)]
  exact uncompetitiveRate_lt_mmRate M.Vmax_pos M.Ks_pos hS (M.one_lt_alpha hI)

/-! ## Kernel-interface projection -/

/-- The mechanism rate law packaged through `ChemLean.Kernel.RateLaw`
evaluates to `M.rate`. -/
theorem rateLaw_rate (S : ℝ) : M.rateLaw.rate S = M.rate S := rfl

end RapidEquilibrium

end UNCOMP
