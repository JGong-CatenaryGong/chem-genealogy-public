/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Concrete witnesses / 具体见证.

  This module provides non-triviality checks: concrete numeric instances of
  the uncompetitive-inhibition law, the mixed-law specialization, the two
  apparent parameters and their common factor, half-saturation, the strict
  upper bound `V/α`, and a fully instantiated rapid-equilibrium mechanism.

  The example mechanism uses `V_max = 12`, substrate binding
  `k_forward = 1`, `k_reverse = 1/2` (so `K_s = 2`), inhibitor binding to ES
  with `k_forward = 1`, `k_reverse = 1/4` (so `K_i = 4`), and inhibitor
  concentration `I = 12`, giving `α = 4`.  At `S = 6` the rate is
  `12·6/(2 + 4·6) = 36/13`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Proofs.Mechanism

namespace UNCOMP

open ChemLean.Kernel

namespace Examples

/-! ## Numeric witnesses for the card's rate law -/

/-- The uncompetitive rate at `V = 12, K = 2, S = 6, α = 4` is `36/13`. -/
theorem uncompetitive_concrete :
    uncompetitiveRate 12 2 6 4 = 36 / 13 := by
  norm_num [uncompetitiveRate]

/-- The mixed-inhibition law at free-enzyme factor `1` and ES factor `4`
agrees with the uncompetitive rate on the same instance. -/
theorem mixed_alpha_one_concrete :
    mixedRate 12 2 6 1 4 = 36 / 13 := by
  norm_num [mixedRate]

/-- The apparent maximum velocity at `V = 12, α = 4` is `3`. -/
theorem apparentVmax_concrete : apparentVmax 12 4 = 3 := by
  norm_num [apparentVmax]

/-- The apparent Michaelis constant at `K = 2, α = 4` is `1/2`. -/
theorem apparentKm_concrete : apparentKm 2 1 4 = 1 / 2 := by
  norm_num [apparentKm]

/-- Both apparent parameters are divided by the same factor `4` on the
concrete instance. -/
theorem same_factor_concrete :
    apparentVmax 12 4 / 12 = apparentKm 2 1 4 / 2 := by
  norm_num [apparentVmax, apparentKm]

/-- Half-saturation: at `S = K/α = 1/2` the rate is exactly `(V/α)/2 = 3/2`. -/
theorem half_saturation_concrete :
    uncompetitiveRate 12 2 (1 / 2) 4 = 3 / 2 := by
  norm_num [uncompetitiveRate]

/-- The rate stays strictly below the apparent maximum velocity on the
concrete instance. -/
theorem rate_lt_apparent_concrete :
    uncompetitiveRate 12 2 6 4 < apparentVmax 12 4 := by
  norm_num [uncompetitiveRate, apparentVmax]

/-- For `α = 4 > 1` both apparent parameters are strictly below their
uninhibited values on the concrete instance. -/
theorem both_apparent_lower_concrete :
    apparentVmax 12 4 < 12 ∧ apparentKm 2 1 4 < 2 := by
  norm_num [apparentVmax, apparentKm]

/-- An uncompetitive factor `α = 4` lowers the rate relative to the
uninhibited `α = 1` law on the concrete instance. -/
theorem inhibited_lt_uninhibited_concrete :
    uncompetitiveRate 12 2 6 4 < uncompetitiveRate 12 2 6 1 := by
  norm_num [uncompetitiveRate]

/-! ## A fully instantiated rapid-equilibrium mechanism -/

/-- Substrate binding equilibrium with `k_forward = 1` and
`k_reverse = 1/2`, so `K_s = 2`. -/
noncomputable def exampleSubstrateBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 2
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- ES–inhibitor binding equilibrium with `k_forward = 1` and
`k_reverse = 1/4`, so `K_i = 4`. -/
noncomputable def exampleInhibitorBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 4
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- The example uncompetitive-inhibition mechanism: `V_max = 12`,
`I = 12`, `K_s = 2`, `K_i = 4`, hence `α = 4`. -/
noncomputable def exampleMechanism : RapidEquilibrium where
  substrateBinding := exampleSubstrateBinding
  inhibitorBinding := exampleInhibitorBinding
  Vmax := 12
  Vmax_pos := by norm_num
  I := 12
  I_nonneg := by norm_num

/-- The example substrate constant is `K_s = 2`. -/
theorem exampleMechanism_Ks : exampleMechanism.Ks = 2 := by
  unfold RapidEquilibrium.Ks exampleMechanism exampleSubstrateBinding
  norm_num [PreEquilibriumApprox.K_eq]

/-- The example inhibitor constant is `K_i = 4`. -/
theorem exampleMechanism_Ki : exampleMechanism.Ki = 4 := by
  unfold RapidEquilibrium.Ki exampleMechanism exampleInhibitorBinding
  norm_num [PreEquilibriumApprox.K_eq]

/-- The example uncompetitive factor is `α = 1 + 12/4 = 4`. -/
theorem exampleMechanism_alpha : exampleMechanism.alpha = 4 := by
  unfold RapidEquilibrium.alpha
  rw [exampleMechanism_Ki]
  norm_num [exampleMechanism]

/-- The example mechanism rate at `S = 6` is `36/13`. -/
theorem exampleMechanism_rate_six : exampleMechanism.rate 6 = 36 / 13 := by
  have h := exampleMechanism.rate_eq_uncompetitiveRate 6 (by norm_num : (0 : ℝ) ≤ 6)
  rw [h]
  rw [show exampleMechanism.Vmax = 12 from rfl, exampleMechanism_Ks,
    exampleMechanism_alpha]
  norm_num [uncompetitiveRate]

/-- The example mechanism conserves enzyme in fractions. -/
theorem exampleMechanism_fraction_sum :
    exampleMechanism.freeFraction 6 + exampleMechanism.esFraction 6 +
      exampleMechanism.esiFraction 6 = 1 := by
  have h := exampleMechanism.fraction_sum (S := 6) (by norm_num : (0 : ℝ) ≤ 6)
  simpa using h

/-- The example mechanism rate is strictly below its apparent maximum
velocity. -/
theorem exampleMechanism_rate_lt_apparentVmax :
    exampleMechanism.rate 6 < apparentVmax 12 4 := by
  rw [exampleMechanism_rate_six]
  norm_num [apparentVmax]

/-- The example inhibitor strictly lowers both apparent parameters. -/
theorem exampleMechanism_both_apparent_lower :
    apparentVmax exampleMechanism.Vmax exampleMechanism.alpha <
        exampleMechanism.Vmax ∧
      apparentKm exampleMechanism.Ks 1 exampleMechanism.alpha <
        exampleMechanism.Ks := by
  constructor
  · exact exampleMechanism.apparentVmax_lt_Vmax (by norm_num : (0 : ℝ) < 12)
  · exact exampleMechanism.apparentKm_lt_Ks (by norm_num : (0 : ℝ) < 12)

/-- The example mechanism rate is strictly below the uninhibited
Michaelis–Menten rate at `S = 6`. -/
theorem exampleMechanism_rate_lt_uninhibited :
    exampleMechanism.rate 6 < mmRate 12 2 6 := by
  have h := exampleMechanism.rate_lt_uninhibited (S := 6)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 12)
  rw [exampleMechanism_Ks] at h
  exact h

end Examples

end UNCOMP
