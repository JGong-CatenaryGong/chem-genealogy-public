/-
  Quantum Yield (TH-000035) — entry module.

  Theory Card statement (zh): 对有限个并联一阶衰变通道，设各通道速率 k_i 非负且
  总速率 Σ_i k_i>0，第 i 个通道的量子产率定义为 k_i/Σ_j k_j。则严格有 Σ_i Φ_i=1。

  Primary declaration: `QuantumYield.quantum_yield_theorem` (proved in
  `Proofs/Core.lean`).  The formalization is `substantive`: conservation uses
  finite-sum algebra and cancellation by a strictly positive total rate; the
  bound uses `Finset.single_le_sum` on the nonnegativity hypothesis; neither is
  a definitional unfolding.

  Scope: the declared finite parallel first-order network only.  Reversible
  steps, bimolecular quenching and concentration-dependent pathways are not
  modelled, and no new chemistry is claimed.
-/
import Statements
import Proofs

namespace QuantumYield

end QuantumYield
