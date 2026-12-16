/-
# Proofs layer

Aggregates the proof modules of the Stokes–Einstein formalization:

* `Proofs/Algebra.lean` — positivity, mobility/drag cancellation, diffusivity
  closed form and product characterization, mean-squared displacement, and the
  proportionality/scaling laws;
* `Proofs/Dimensions.lean` — kernel `Dimension` identities for the viscosity,
  Stokes coefficient, mobility, diffusivity, and mean-squared displacement, plus
  coherent-SI factor checks for the three `SIUnit` values of the card.
-/
import Proofs.Algebra
import Proofs.Dimensions