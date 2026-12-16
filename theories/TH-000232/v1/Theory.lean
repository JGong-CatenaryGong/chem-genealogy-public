import Definitions
import Statements
import Proofs

/-!
# Photon-Counting Quantum Yield of a Single Prompt Emitting State (TH-000232)

This artifact formalizes a single homogeneous prompt emitting state with
population `N(t)`, initial population `N(0) = N0 > 0`, radiative rate `kr > 0`
and total nonradiative rate `knr ≥ 0`.  The population obeys
`N'(t) = -(kr + knr) N(t)` with no feeding or reverse population transfer.

The main theorem `PHOTONQY.quantumYield_from_population` proves, on the physical
domain `t ≥ 0`:

* `N(t) = N0 exp(-(kr + knr) t)` and it satisfies the decay equation with the
  given initial value;
* the lifetime is `τ = (kr + knr)⁻¹`;
* the complete radiative photon count is `N_γ = N0 kr / (kr + knr)`;
* the photon-counting quantum yield is `Φ = kr / (kr + knr) = kr τ`;
* the rates are reconstructed as `kr = Φ / τ` and `knr = (1 - Φ) / τ`.

The auxiliary theorem `PHOTONQY.population_unique_nonneg` records uniqueness of
the solution of the decay equation on `t ≥ 0`; the concrete witnesses are in
`Proofs/Examples.lean`.

The photon count is represented by a Mathlib Bochner integral over `(0, ∞)` and
evaluated using the improper exponential integral.  The shared kernel interfaces
`ChemLean.Kernel.ConcentrationTrajectory`, `ChemLean.Kernel.QuantityConvention`
and `ChemLean.Kernel.SIUnit` are reused for the population trajectory and its
unit/reference conventions.
-/
