/-
Concrete non-vacuity witnesses for TH-000238.

The association constant is fixed at `K = 1`.  At `C = 1` the discriminant
square root is `3`, so the unique positive equilibrium is `m = 1/2`,
`d = 1/4`, with monomer and dimer-unit fractions both `1/2`.  At `C = 3` the
discriminant square root is `5`, so `m = 1`, `d = 1`, with fractions `1/3` and
`2/3`.  These exact values check the closed-form solution, the fraction
formulas, and the strict monotonicity conclusions of the main theorem.
-/
import Statements

namespace DIMEREQ

noncomputable section

/-- At `K = 1` and `C = 1`, the equilibrium monomer concentration is `1/2`. -/
theorem witness_monomerConc_one : monomerConc 1 1 = 1 / 2 := by
  norm_num [monomerConc, discriminantSqrt]

/-- At `K = 1` and `C = 1`, the equilibrium dimer concentration is `1/4`. -/
theorem witness_dimerConc_one : dimerConc 1 1 = 1 / 4 := by
  norm_num [dimerConc, monomerConc, discriminantSqrt]

/-- At `K = 1` and `C = 3`, the equilibrium monomer concentration is `1`. -/
theorem witness_monomerConc_three : monomerConc 1 3 = 1 := by
  norm_num [monomerConc, discriminantSqrt]

/-- At `K = 1` and `C = 3`, the equilibrium dimer concentration is `1`. -/
theorem witness_dimerConc_three : dimerConc 1 3 = 1 := by
  norm_num [dimerConc, monomerConc, discriminantSqrt]

/-- Exact values of the concentrations, fractions, and strict monotonicity
change between `C = 1` and `C = 3` at `K = 1`. -/
theorem witness_values :
    monomerConc 1 1 = 1 / 2 ∧
    dimerConc 1 1 = 1 / 4 ∧
    monomerFraction 1 1 = 1 / 2 ∧
    dimerFraction 1 1 = 1 / 2 ∧
    monomerConc 1 3 = 1 ∧
    dimerConc 1 3 = 1 ∧
    monomerFraction 1 3 = 1 / 3 ∧
    dimerFraction 1 3 = 2 / 3 ∧
    monomerFraction 1 3 < monomerFraction 1 1 ∧
    dimerFraction 1 1 < dimerFraction 1 3 := by
  norm_num [monomerConc, dimerConc, monomerFraction, dimerFraction, discriminantSqrt]

/-- The concrete positive equilibrium `(m, d) = (1/2, 1/4)` at `K = 1` and
`C = 1`. -/
theorem witness_equilibrium : IsPositiveEquilibrium 1 1 (1 / 2) (1 / 4) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · norm_num

/-- Direct instance of `equilibrium_characterization` at `K = 1`, `C = 1`:
the explicit pair `(1/2, 1/4)` is a positive equilibrium and is the unique
positive equilibrium for those parameters. -/
theorem witness_main_theorem_instance :
    IsPositiveEquilibrium 1 1 (1 / 2) (1 / 4) ∧
      (∀ m d : ℝ, IsPositiveEquilibrium 1 1 m d →
        m = 1 / 2 ∧ d = 1 / 4) := by
  have h := equilibrium_characterization (K := 1) (C := 1) (by norm_num) (by norm_num)
  rw [witness_monomerConc_one, witness_dimerConc_one] at h
  exact ⟨h.1, h.2.1⟩

/-- The concrete pair `(m, d) = (1, 1)` at `K = 1`, `C = 3` is a positive
equilibrium. -/
theorem witness_equilibrium_three : IsPositiveEquilibrium 1 3 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
  · norm_num

end

end DIMEREQ
