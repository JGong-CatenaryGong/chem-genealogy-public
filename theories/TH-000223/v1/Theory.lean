import Definitions
import Proofs
import Statements

/-!
# DMET Schmidt bath and bath-orbital rank (TH-000223)

This package formalizes the two distinct DMET counts of the theory card:

* the fragment many-body determinant basis has `N_A = 2^n` states
  (`DMET.determinant_bound_cardinality`);
* SVD/Schmidt decomposition represents the fragment–environment wavefunction
  by at most `N_A = 2^n` fragment–bath product terms
  (`DMET.schmidt_bath_bound`, `DMET.SchmidtDecomposition`);
* in the Slater-determinant bath construction the number of bath orbitals is
  `r = rank(D_AA)`, with `r ≤ n`, and these orbitals are linearly independent
  and span the fragment one-particle RDM column space
  (`DMET.slater_bath_orbital_rank`, `DMET.BathOrbitals`);
* the two counts are strictly different: `rank(D_AA) < 2^n`
  (`DMET.orbital_rank_strictly_below_detBound`);
* exact product-state expansions have rank lower bound `Ψ.rank ≤ r`
  (`DMET.product_expansion_rank_lower_bound`), while the bound is not saturated
  by every wavefunction (`DMET.witness_bound_not_saturated`).

Primary declaration: `DMET.main_theorem`.
-/
