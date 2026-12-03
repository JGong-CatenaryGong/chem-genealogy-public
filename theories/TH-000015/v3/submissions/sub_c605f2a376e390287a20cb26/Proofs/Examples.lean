/-
  Theory TH-000015 — Competitive Inhibition (竞争性抑制)
  Concrete witnesses / 具体见证.

  This module provides non-triviality checks: concrete numeric instances of
  the competitive-inhibition law, the `β = 1` mixed-law specialization, the
  apparent parameters, half-saturation, the strict upper bound `V`, the
  lowering of the rate by an inhibitor, and a fully instantiated
  rapid-equilibrium mechanism.

  The example mechanism uses `V_max = 12`, substrate binding
  `k_forward = 1`, `k_reverse = 1/2` (so `K_s = 2`), inhibitor binding
  `k_forward = 1`, `k_reverse = 1/4` (so `K_i = 4`), and inhibitor
  concentration `I = 12`, giving `α = 4`.  At `S = 6` the rate is
  `12·6/(4·2 + 6) = 36/7`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Proofs.Mechanism

namespace COMP

open ChemLean.Kernel

namespace Examples

/-! ## Numeric witnesses for the card's rate law -/

/-- The competitive rate at `V = 12, K = 2, S = 6, α = 4` is `36/7`. -/
theorem competitive_concrete :
    competitiveRate 12 2 6 4 = 36 / 7 := by
  norm_num [competitiveRate]

/-- The mixed-inhibition law at `β = 1` agrees with the competitive rate on
the same instance. -/
theorem mixed_beta_one_concrete :
    mixedRate 12 2 6 4 1 = 36 / 7 := by
  norm_num [mixedRate]

/-- The apparent Michaelis constant at `K = 2, α = 4, β = 1` is `8`. -/
theorem apparentKm_concrete : apparentKm 2 4 1 = 8 := by
  norm_num [apparentKm]

/-- The apparent maximum velocity at `V = 12, β = 1` is the original `12`. -/
theorem apparentVmax_concrete : apparentVmax 12 1 = 12 := by
  norm_num [apparentVmax]

/-- Half-saturation: at `S = α K = 8` the rate is exactly `V/2 = 6`. -/
theorem half_saturation_concrete :
    competitiveRate 12 2 8 4 = 6 := by
  norm_num [competitiveRate]

/-- The rate stays strictly below the maximum velocity on the concrete
instance. -/
theorem rate_lt_max_concrete : competitiveRate 12 2 6 4 < 12 := by
  norm_num [competitiveRate]

/-- An inhibitor with `α = 4` lowers the rate relative to the uninhibited
`α = 1` law on the concrete instance. -/
theorem inhibited_lt_uninhibited_concrete :
    competitiveRate 12 2 6 4 < competitiveRate 12 2 6 1 := by
  norm_num [competitiveRate]

/-! ## A fully instantiated rapid-equilibrium mechanism -/

/-- Substrate binding equilibrium with `k_forward = 1` and
`k_reverse = 1/2`, so `K_s = 2`. -/
noncomputable def exampleSubstrateBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 2
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- Inhibitor binding equilibrium with `k_forward = 1` and
`k_reverse = 1/4`, so `K_i = 4`. -/
noncomputable def exampleInhibitorBinding : PreEquilibriumApprox where
  kForward := 1
  kReverse := 1 / 4
  kForward_pos := by norm_num
  kReverse_pos := by norm_num

/-- The example competitive-inhibition mechanism: `V_max = 12`,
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

/-- The example apparent factor is `α = 1 + 12/4 = 4`. -/
theorem exampleMechanism_alpha : exampleMechanism.alpha = 4 := by
  unfold RapidEquilibrium.alpha alphaOfInhibitor
  rw [exampleMechanism_Ki]
  norm_num [exampleMechanism]

/-- The example mechanism rate at `S = 6` is `36/7`. -/
theorem exampleMechanism_rate_six : exampleMechanism.rate 6 = 36 / 7 := by
  have h := exampleMechanism.rate_eq_competitiveRate 6 (by norm_num : (0 : ℝ) ≤ 6)
  rw [h]
  rw [show exampleMechanism.Vmax = 12 from rfl, exampleMechanism_Ks, exampleMechanism_alpha]
  norm_num [competitiveRate]

/-- The example mechanism conserves enzyme in fractions. -/
theorem exampleMechanism_fraction_sum :
    exampleMechanism.freeFraction 6 + exampleMechanism.esFraction 6 +
      exampleMechanism.eiFraction 6 = 1 := by
  have h := exampleMechanism.fraction_sum (S := 6) (by norm_num : (0 : ℝ) ≤ 6)
  simpa using h

/-- The example mechanism rate is strictly below `V_max`. -/
theorem exampleMechanism_rate_lt_Vmax : exampleMechanism.rate 6 < 12 := by
  have h := exampleMechanism.rate_lt_Vmax (S := 6) (by norm_num : (0 : ℝ) < 6)
  simpa [exampleMechanism, exampleMechanism_Ks] using h

/-- The example inhibitor strictly raises the apparent Michaelis constant
above `K_s = 2`. -/
theorem exampleMechanism_apparentKm_gt :
    (2 : ℝ) < apparentKm 2 4 1 := by
  norm_num [apparentKm]

/-- The example mechanism rate is strictly below the uninhibited
Michaelis–Menten rate at `S = 6`. -/
theorem exampleMechanism_rate_lt_uninhibited :
    exampleMechanism.rate 6 < mmRate 12 2 6 := by
  have h := exampleMechanism.rate_lt_uninhibited (S := 6)
    (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 12)
  rw [exampleMechanism_Ks] at h
  exact h

end Examples

end COMP
