import Definitions
import Proofs
import Statements
import ChemLean.Kernel.Units

/-!
# Thomas–Reiche–Kuhn oscillator-strength sum rule (TH-000088)

For `Ĥ = p̂²/(2mₑ) + V(x̂)` with a complete orthonormal eigenbasis, with
`ω_kn = (E k - E n)/ℏ` and `f k n = 2mₑ ω_kn |⟨k|x̂|n⟩|²/ℏ`, summing over every
final state `k` (states below `n` included) gives `∑ₖ f k n = 1`.  The identity
follows from the canonical double-commutator value `⟨n|[x̂,[Ĥ,x̂]]|n⟩ = ℏ²/mₑ`.
For `N` independent electrons the one-coordinate sum is `N`; for an isotropic
three-dimensional one-electron system the summed vector strength is `3`.

The rule assumes nonrelativistic motion, a velocity-independent local potential
and a complete basis; a truncated spectral sum need not saturate it
(`TRK.witness_truncated_fails`).

Entry points: `TRK.Card.card_trk_sum_rule` (primary),
`TRK.Card.card_double_commutator`, `TRK.Card.card_trk_total_independent`,
`TRK.Card.card_trk_isotropic_3d`.
-/
