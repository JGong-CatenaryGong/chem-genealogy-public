import Definitions
import Statements
import Proofs

/-!
# Twisted Intramolecular Charge Transfer in a Constrained Two-State Network
(TH-000237, TICTNET)

This theory formalizes twisted intramolecular charge transfer as a
torsion-dependent transition between locally excited (LE*) and charge-transfer
(CT*) states in an agent-specified constrained two-state network.  A torsional
configuration space `Q` carries an explicit step relation and a CT-forming
region `Θ`; accessible domains satisfy `D_agg ⊆ D_sol ⊆ Q`.

The main conditional predictions are:

* if `D_agg ∩ Θ = ∅`, no torsional path inside `D_agg` reaches `Θ`;
* a higher aggregation barrier `G(D_agg) > G(D_sol)` gives a lower CT rate
  `k_CT(D_agg) < k_CT(D_sol)` in the finite-barrier model
  `k_CT(D) = A * exp(-G(D) / (R * T))` with shared positive `A`, `R`, `T`;
* under irreversible CT formation and a dark CT state, the LE emission yield
  `Y_LE = k_r / (k_r + k_nr + k_CT)` is strictly decreasing in `k_CT`, so the
  barrier-induced rate reduction strictly increases `Y_LE`.

These are conditional statements.  The theory does not assert a universal
polarity response, does not assert that every aggregate suppresses TICT, and
makes no fixed-sign claim for the experimentally observed emission when CT* is
itself emissive or reverse transfer is important; those caveats are recorded
in `report.json` as scope limitations.

Main declarations: `TICT.main_predictions`,
`TICT.no_path_to_CT`, `TICT.kCT_lt_of_barrier_gt`,
`TICT.emissionYield_strictAnti`, `TICT.emissionYield_agg_gt_sol`.

The finite-barrier rate reuses the shared kernel
`ChemLean.Kernel.ArrheniusInterface`; units and conventions reuse
`ChemLean.Kernel.Units.QuantityConvention`.
-/
