import Statements

/-!
# Rabi oscillations: entry module
-/

set_option maxHeartbeats 800000

namespace RABI

/-- Summary statement: the generalized Rabi frequency controls the spectrum, the
transfer bound, the oscillation period and the resonant complete inversion. -/
theorem theory_summary (Delta Omega : ℝ) : Result Delta Omega :=
  Result_proof Delta Omega

end RABI
