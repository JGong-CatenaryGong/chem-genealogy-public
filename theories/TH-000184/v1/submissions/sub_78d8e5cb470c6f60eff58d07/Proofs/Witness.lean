import Definitions
import Mathlib.Tactic.NormNum

/-!
# Lindemann mechanism: concrete witness and nontriviality checks

The benchmark mechanism uses `k1 = 2`, `km1 = 1`, `k2 = 3`.  Its effective
coefficient is nonconstant: at `[M] = 1` it equals `3/2`, at `[M] = 2` it equals
`12/5`, and the high-pressure limit `k1*k2/km1 = 6` differs from the
low-pressure slope `k1 = 2`.
-/

namespace LINDEMANN

noncomputable section

/-- Benchmark parameter set `k1 = 2`, `k_{-1} = 1`, `k2 = 3`. -/
def benchmarkMechanism : LindemannMechanism where
  k1 := 2
  km1 := 1
  k2 := 3
  k1_pos := by norm_num
  km1_pos := by norm_num
  k2_pos := by norm_num

/-- At `[M] = 1`, `k_uni = 3/2`. -/
theorem benchmark_effectiveRateCoefficient_one :
    effectiveRateCoefficient benchmarkMechanism 1 = 3 / 2 := by
  norm_num [effectiveRateCoefficient, benchmarkMechanism]

/-- At `[M] = 2`, `k_uni = 12/5`. -/
theorem benchmark_effectiveRateCoefficient_two :
    effectiveRateCoefficient benchmarkMechanism 2 = 12 / 5 := by
  norm_num [effectiveRateCoefficient, benchmarkMechanism]

/-- At `[M] = 1`, the derivative value is `9/8`. -/
theorem benchmark_derivative_at_one :
    benchmarkMechanism.k1 * benchmarkMechanism.k2 ^ 2 /
      (benchmarkMechanism.km1 * 1 + benchmarkMechanism.k2) ^ 2 = 9 / 8 := by
  norm_num [benchmarkMechanism]

/-- The benchmark mechanism satisfies several distinct numerical checks:
strict growth between `[M] = 1` and `[M] = 2`, a positive derivative value,
and the reciprocal identity. -/
theorem benchmark_nontrivial :
    effectiveRateCoefficient benchmarkMechanism 1 = 3 / 2 ∧
    effectiveRateCoefficient benchmarkMechanism 2 = 12 / 5 ∧
    effectiveRateCoefficient benchmarkMechanism 1 <
      effectiveRateCoefficient benchmarkMechanism 2 ∧
    benchmarkMechanism.k1 * benchmarkMechanism.k2 ^ 2 /
      (benchmarkMechanism.km1 * 1 + benchmarkMechanism.k2) ^ 2 = 9 / 8 ∧
    (effectiveRateCoefficient benchmarkMechanism 1)⁻¹ = 2 / 3 := by
  norm_num [effectiveRateCoefficient, benchmarkMechanism]

/-- The low-pressure slope and the high-pressure limit are distinct for the
benchmark mechanism (`2 ≠ 6`), so the falloff is genuine rather than a
constant first-order coefficient. -/
theorem benchmark_low_high_limits_distinct :
    benchmarkMechanism.k1 ≠
      benchmarkMechanism.k1 * benchmarkMechanism.k2 / benchmarkMechanism.km1 := by
  norm_num [benchmarkMechanism]

/-- Existence of a mechanism with strictly increasing, positive effective rate
coefficient. -/
theorem exists_nontrivial_mechanism :
    ∃ mech : LindemannMechanism,
      0 < effectiveRateCoefficient mech 1 ∧
      effectiveRateCoefficient mech 1 < effectiveRateCoefficient mech 2 :=
  ⟨benchmarkMechanism,
    by norm_num [effectiveRateCoefficient, benchmarkMechanism],
    by norm_num [effectiveRateCoefficient, benchmarkMechanism]⟩

end

end LINDEMANN
