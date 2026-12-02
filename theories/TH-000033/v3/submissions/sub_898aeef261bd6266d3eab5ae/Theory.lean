/-
  Theory.lean -- entry point for TH-000033 (Kasha-Vavilov Rule)
  Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0.

  The primary theorem is exactly the card's four-part adjudication: two
  pointwise independence witnesses with loss at the lowest level, the iff under
  a positive lowest-level internal-conversion rate, and separation at the
  lossless boundary.  All premises are explicit in the statement or in the
  `RateData` bundle; nothing is hidden in a definition.
-/
import Definitions
import Statements
import Proofs

set_option maxHeartbeats 0

noncomputable section

namespace KashaVavilov

theorem kashaNotVavilovStatement : KashaNotVavilovStatement :=
  kashaRule_not_implies_vavilovAt

theorem vavilovNotKashaStatement : VavilovNotKashaStatement :=
  vavilovAt_not_implies_kashaRule

theorem equivUnderLossStatement : EquivUnderLossStatement := equiv_under_loss

theorem losslessSeparationStatement : LosslessSeparationStatement :=
  lossless_separates_kasha_vavilov

theorem nontrivialityStatement : NontrivialityStatement := nontrivial_witness

/-- The card's four-part adjudication, with no extra conjunct. -/
theorem kashaVavilovAdjudication : AdjudicationStatement :=
  ⟨kashaRule_not_implies_vavilovAt, vavilovAt_not_implies_kashaRule,
    equiv_under_loss, lossless_separates_kasha_vavilov⟩

end KashaVavilov
