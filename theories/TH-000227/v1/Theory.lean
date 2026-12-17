import Statements

/-!
# Adiabatic-Connection Correlation-Energy Integral (`TH-000227`, `ACHYB`)

For `0 ≤ λ ≤ 1`, the density-fixed adiabatic connection follows ground states
`Ψ_λ` of `T + λ V_ee + V_ext^λ` with a common electron density `ρ`.  With
`W_λ = ⟨Ψ_λ|V_ee|Ψ_λ⟩ - U[ρ]`, the artifact defines

* `E_xc = ∫₀¹ W_λ dλ` (`xcEnergy`),
* `E_x = W_0` (`exactExchange`),
* `E_c = E_xc - E_x` (`correlationEnergy`),

and proves the primary identity

`E_c = ∫₀¹ [⟨Ψ_λ|V_ee|Ψ_λ⟩ - ⟨Ψ_0|V_ee|Ψ_0⟩] dλ`

in `ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling`.

The path assumptions are carried explicitly by `AdiabaticConnectionPath`:
density-fixed admissible ground-state minimizers for every coupling in
`[0, 1]` and interval integrability of `W_λ`.  The theorem says nothing about
constructing an explicit correlation functional or justifying arbitrary hybrid
interpolations.  The concrete `linearWitness` shows that the correlation
integral is nonzero in a valid path and that `E_xc ≠ E_c` whenever `W_0 ≠ 0`.
-/

namespace ChemLean.ACHYB

open MeasureTheory Set

#print axioms correlationEnergy_eq_integral_ee_sub_zeroCoupling
#print axioms main
#print axioms xcEnergy_eq_correlationEnergy_add_exactExchange
#print axioms xcEnergy_eq_correlationEnergy_iff_exactExchange_eq_zero
#print axioms linearWitness_values

end ChemLean.ACHYB
