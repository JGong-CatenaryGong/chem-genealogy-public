import Proofs

/-!
# Dynamic Excimer Formation × Single-State Photon-Counting Quantum Yield

This relation artifact compares TH-000239 v1 (`EXCIMERKIN`) with TH-000232 v1 (`PHOTONQY`) in the
explicit candidate space recorded in `report.json`.

The primary declaration `ChemRelation.Result` proves that, when the excimer's total loss `kD` is
entirely radiative and each radiative event contributes one collected photon, the ideal complete-time
delayed-excimer photon count is

`N0 * PHOTONQY.quantumYield N0 kfM kM = N0 * kfM / (kM + kfM)`.

The proof covers both the nondegenerate and degenerate left branches. It uses the right endpoint's
single-exponential photon-count theorem for the nondegenerate branch and the Gamma integral for the
degenerate branch. The right yield is interpreted as the initial monomer's excimer-formation
branching probability, not as a claim that the delayed excimer trajectory is a prompt single-state
trajectory. `ChemRelation.excimer_not_prompt_population` proves that trajectory-level distinction,
and `ChemRelation.witness_bridge_failure_distinguishable` records the quantitative effect of dropping
the all-radiative bridge.
-/
