import Definitions
import Proofs
import Statements
import ChemLean.Kernel.Units

/-!
# Two-body alpha-decay recoil energy partition (TH-000141)

Nonrelativistic two-body decay of a parent at rest.  With final masses `m_R`
(daughter) and `m_α` (alpha particle), momentum conservation gives equal momentum
magnitudes, and the disintegration energy `Q` is split as

`E_α = Q m_R/(m_R + m_α)`,  `E_R = Q m_α/(m_R + m_α)`,

so that `E_R/E_α = m_α/m_R` and `E_R + E_α = Q`.  The same algebra covers any
nonrelativistic two-body decay with `Q > 0`; relativistic kinematics, electronic
excitation, photon recoil and additional emitted particles are outside the model.

Entry points: `RECOIL.Card.card_recoil_partition` (primary),
`RECOIL.Card.card_alpha_energy`, `RECOIL.Card.card_daughter_energy`,
`RECOIL.Card.card_energy_ratio`, `RECOIL.Card.card_energy_sum`,
`RECOIL.Card.card_momentum_conservation`,
`RECOIL.Card.card_fractions_sum_one`.
-/
