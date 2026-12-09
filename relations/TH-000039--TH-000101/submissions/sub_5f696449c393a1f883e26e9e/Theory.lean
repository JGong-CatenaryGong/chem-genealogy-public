/-
  ChemLean relation task — entry module.

  LEFT  endpoint: TH-000039 v3, Stokes Shift (ΔE_Stokes = 2λ, independent of e00).
  RIGHT endpoint: TH-000101 v3, Kramers–Kronig causal optical-response relations.

  Relation verdict: `distinguishability`.  Inside the candidate space of
  constant offsets of the "upper / real" component, the left interface is
  offset-invariant (`StokesShift.genericShift_offset_invariant`) while the right
  interface is offset-rigid: for every susceptibility satisfying the bare
  Kramers–Kronig relations, a constant offset of `χ′` preserves them iff it is
  zero.  No quantitative bridge (energy ↔ frequency, λ ↔ χ) is established:
  the interfaces share no primitive symbol and no observable.

  Primary declaration: `ChemRelation.Result` (proved in `Proofs.lean`).
-/
import Statements
import Proofs
