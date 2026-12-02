/-
  Theory TH-000020 — Quasi-Steady-State Approximation (准稳态近似)
  Proof aggregator and kernel-interface lemmas.

  `Proofs.Algebra` contains the real-algebraic core.  This module exposes
  it as the single `Proofs` import used by `Statements`, and records how
  the local construction reuses the shared kernel interfaces
  `ChemLean.Kernel.SteadyStateApprox` and `ChemLean.Kernel.RateLaw`.
-/
import Proofs.Algebra

namespace QSSA

open ChemLean.Kernel

namespace Mechanism

variable (M : Mechanism)

/-- The kernel `SteadyStateApprox` marker built from a trajectory
projects back to the ES rate process it was built from. -/
theorem steadyStateApproxOf_intermediateRate
    (E S ES : ConcentrationTrajectory)
    (h : ∀ t, M.esRateProcess E S ES t = 0) :
    (M.steadyStateApproxOf E S ES h).intermediateRate = M.esRateProcess E S ES :=
  rfl

/-- The kernel `SteadyStateApprox` marker built from a QSSA trajectory
has identically vanishing intermediate rate. -/
theorem steadyStateApproxOf_isSteady
    (E S ES : ConcentrationTrajectory)
    (h : ∀ t, M.esRateProcess E S ES t = 0) :
    ∀ t, (M.steadyStateApproxOf E S ES h).intermediateRate t = 0 :=
  fun t => (M.steadyStateApproxOf E S ES h).isSteady t

/-- The kernel `RateLaw` wrapper evaluates to `qssaRate`. -/
theorem qssaRateLaw_rate (S : ℝ) : M.qssaRateLaw.rate S = M.qssaRate S :=
  rfl

end Mechanism

end QSSA
