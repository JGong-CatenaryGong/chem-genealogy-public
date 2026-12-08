/-
  ChemLean — TH-000050 Linear Variation Method (Rayleigh–Ritz).

  Entry module.

  The artifact formalises the Rayleigh–Ritz chain of the card:

  * `LinearVariation.stationary_implies_secular` — minimising the variational
    energy over the coefficients gives the secular equations
    $\sum_j(H_{ij}-ES_{ij})c_j=0$;
  * `LinearVariation.det_eq_zero_of_secular_solution` — a nontrivial solution
    requires $\det(H-ES)=0$;
  * `LinearVariation.SpectralResolution.ground_le_variationalEnergy` and
    `LinearVariation.secular_root_ge_exact_ground` — the roots are upper bounds
    for the lowest exact energy;
  * `LinearVariation.secular_solution_energy_identity` — the corresponding
    eigenvectors give the approximate states.

  The single bundled statement is `LinearVariation.rayleigh_ritz_secular_chain`.
-/
import Statements
import Proofs

namespace LinearVariation

end LinearVariation
