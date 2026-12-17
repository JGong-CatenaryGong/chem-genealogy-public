import Definitions
import Proofs
import Statements

/-!
# Fermionic second quantization and Fock algebra (TH-000209)

This package formalizes the finite-mode fermionic canonical-anticommutation
algebra of the theory card.

* The Fock space `FOCK.Fock K` is spanned by occupation states
  `|n_1,…,n_K⟩` with `n_i ∈ {0,1}` (`FOCK.fockBasis`, `FOCK.fockBasis_span`).
* The annihilation and creation operators `FOCK.ann`, `FOCK.cre` obey the
  canonical anticommutation relations
  `{a_i,a_j} = {a_i†,a_j†} = 0` and `{a_i,a_j†} = δ_ij I`
  (`FOCK.car_ann_ann`, `FOCK.car_cre_cre`, `FOCK.car_ann_cre`).
* Hence `a_i² = (a_i†)² = 0` (`FOCK.ann_sq`, `FOCK.cre_sq`) and `a_i|0⟩ = 0`
  (`FOCK.ann_vacuum`) for the normalized vacuum `FOCK.vacuumVec`.
* The mode occupation operator `n̂_i = a_i† a_i` has eigenvalue `n_i`
  (`FOCK.numOp_basis`) and the total number operator `N̂ = ∑_i n̂_i` has
  eigenvalue `∑_i n_i` (`FOCK.totalNum_basis`).
* Applying a creation operator to an already occupied mode annihilates the state
  (`FOCK.cre_occupied_vanish`), and exchanging the order of two distinct
  creation operators introduces a minus sign (`FOCK.cre_exchange_sign`, with the
  concrete two-mode witnesses `FOCK.witness_cre_order_plus` and
  `FOCK.witness_cre_order_minus`).
* `dim ℱ = 2^K` (`FOCK.fock_dim`, `FOCK.occ_card`).

Primary declaration: `FOCK.main_theorem`.
-/
