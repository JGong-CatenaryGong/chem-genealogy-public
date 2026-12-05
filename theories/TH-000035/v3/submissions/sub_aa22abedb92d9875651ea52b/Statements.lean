/-
  Quantum Yield (TH-000035) — proposition-level statements.

  These abbreviations package the Theory Card's claims in Prop form so that
  later relation analysis can consume them without unfolding the model.
  All proofs live under `Proofs/`; nothing here is axiomatic.
-/
import Definitions

namespace QuantumYield

/-- Card claim: the channel yields of the declared network sum to one. -/
abbrev YieldConservationStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι),
    (∑ i : ι, quantumYield N i) = 1

/-- Consequence of the card's nonnegativity hypothesis: each yield lies in
    $[0,1]$. -/
abbrev YieldBoundsStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) (i : ι),
    0 ≤ quantumYield N i ∧ quantumYield N i ≤ 1

/-- A channel has strictly positive yield exactly when its rate is strictly
    positive: the geometric / photochemical channel is open. -/
abbrev YieldPositivityStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) (i : ι),
    0 < quantumYield N i ↔ 0 < N.rate i

/-- **Card-level statement**: conservation identity, the bound coming from the
    nonnegativity hypothesis, and the strict-positivity characterisation. -/
abbrev QuantumYieldStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι),
    (∑ i : ι, quantumYield N i) = 1 ∧
    (∀ i : ι, 0 ≤ quantumYield N i ∧ quantumYield N i ≤ 1) ∧
    (∀ i : ι, 0 < quantumYield N i ↔ 0 < N.rate i)

end QuantumYield
