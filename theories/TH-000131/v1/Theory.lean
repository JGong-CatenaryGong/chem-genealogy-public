import Statements

/-!
# Theory entry point: Gillespie direct method (TH-000131)

The formalization lives in the files

* `Definitions.lean` — total propensity, survival function, channel weight,
  channel density, and the stoichiometric state update (kernel reuse);
* `Proofs.lean` — the exact next-reaction statistics;
* `Statements.lean` — the card's claims restated against the proofs.

Main declaration: `GILLESPIE.exact_next_reaction`.
-/
