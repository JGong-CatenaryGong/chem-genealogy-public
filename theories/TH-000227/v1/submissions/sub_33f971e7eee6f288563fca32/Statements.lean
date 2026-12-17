import Proofs

/-!
# Adiabatic-connection correlation-energy statements

The central theorem isolates the correlation part by subtracting the
zero-coupling exchange endpoint from the density-fixed exchange–correlation
integral.  The same module records the separation between the full
exchange–correlation integral and the correlation integral and assembles the
endpoint/subtraction identities.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- **Primary theorem — adiabatic-connection correlation-energy integral.**
For every density-fixed adiabatic-connection path with integrable `W_λ`,
the correlation energy equals
`∫₀¹ [⟨Ψ_λ|V_ee|Ψ_λ⟩ - ⟨Ψ_0|V_ee|Ψ_0⟩] dλ`. -/
theorem correlationEnergy_eq_integral_ee_sub_zeroCoupling
    (P : AdiabaticConnectionPath) :
    correlationEnergy P =
      ∫ lam in (0 : ℝ)..1, (couplingEE P lam - couplingEE P 0) := by
  rw [correlationEnergy_eq_integral_correlationIntegrand]
  rfl

/-- Equivalent form: `E_c = ∫₀¹ (W_λ - W_0) dλ`. -/
theorem correlationEnergy_eq_integral_W_sub_exactExchange
    (P : AdiabaticConnectionPath) :
    correlationEnergy P =
      ∫ lam in (0 : ℝ)..1, (W P lam - W P 0) := by
  rw [correlationEnergy_eq_integral_correlationIntegrand]
  apply intervalIntegral.integral_congr
  intro lam _hlam
  exact (W_sub_W_zero P lam).symm

/-- Assembled main result: the correlation integral, the exchange subtraction,
and the exchange-plus-correlation decomposition of `E_xc`. -/
theorem main (P : AdiabaticConnectionPath) :
    correlationEnergy P =
        ∫ lam in (0 : ℝ)..1, (couplingEE P lam - couplingEE P 0) ∧
      correlationEnergy P =
        ∫ lam in (0 : ℝ)..1, (W P lam - W P 0) ∧
      xcEnergy P = correlationEnergy P + exactExchange P := by
  refine ⟨correlationEnergy_eq_integral_ee_sub_zeroCoupling P,
    correlationEnergy_eq_integral_W_sub_exactExchange P, ?_⟩
  exact xcEnergy_eq_correlationEnergy_add_exactExchange P

end

end ChemLean.ACHYB
