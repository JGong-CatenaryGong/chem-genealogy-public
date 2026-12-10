/-
Entry module for TH-000105, "Fano Discrete–Continuum Interference Lineshape"
(Fano 离散态–连续谱干涉线型).

Layers:
* `Definitions` — profile `F_q(ε) = D^2 (q + ε)^2 / (1 + ε^2)`, reduced energy
  `ε = 2 (E - E_r) / Γ`, energy-axis lineshape, convention record, and the
  elementary facts (denominator positivity, nonnegativity, zero set).
* `Statements` — one theorem per clause of the theory card: the destructive
  interference zero, both limits `ε → ±∞`, the global bound, the finite maximum
  at `ε = 1/q` and its uniqueness, the `q = 0` symmetric antiresonance, and the
  energy-axis counterparts.
* `Proofs` — the bundled theorem `FANO.fano_ideal_profile` (and its energy-axis
  form) together with concrete numerical non-triviality checks.

The model is the standard single-discrete-state / single-continuum interference
model; overlapping resonances, multiple continua and non-trivial backgrounds are
explicitly outside the scope of these statements.
-/
import Definitions
import Statements
import Proofs
