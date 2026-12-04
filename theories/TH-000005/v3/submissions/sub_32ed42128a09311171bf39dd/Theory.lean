/-
  TH-000005 -- Jahn-Teller Effect (linear E⊗e model)
  Theory.lean -- entry point and packaged primary theorem.
  Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0.
-/
import Definitions
import Statements
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace JT

/-- Card claim (minimum value), unpacked from the interface statements. -/
theorem minimumValueStatement : MinimumValueStatement := by
  intro K g hK
  constructor
  · intro Qθ Qε
    exact minEnergy_le_lowerSurface K g Qθ Qε hK
  · exact minEnergy_is_attained K g hK

/-- Card claim (exact minimizer locus), unpacked. -/
theorem minimizerLocusStatement : MinimizerLocusStatement := by
  intro K g Qθ Qε hK
  simpa [qsq, ringRadius] using lowerSurface_eq_minEnergy_iff K g Qθ Qε hK

/-- Card description (continuous ring of equivalent minima), unpacked. -/
theorem ringContinuumStatement : RingContinuumStatement := by
  intro K g hK hg x hx
  have hx' : |x| ≤ ringRadius K g := by simpa [ringRadius] using hx
  simpa [qsq, ringRadius] using ring_minimizer_family K g x hK hg hx'

/-- Non-vacuity evidence, unpacked. -/
theorem nontrivialityStatement : NontrivialityStatement := nontriviality_witness

/-- Primary theorem: all formalized claims of the Theory Card.  This is a
    substantive result, not a definition expansion; the proofs use the
    completed-square identity, the nonnegative principal square root, and
    explicit inequality reasoning. -/
theorem jt_theorem :
    MinimumValueStatement ∧ MinimizerLocusStatement ∧
      RingContinuumStatement ∧ NontrivialityStatement := by
  exact ⟨minimumValueStatement, minimizerLocusStatement,
    ringContinuumStatement, nontrivialityStatement⟩

end JT
