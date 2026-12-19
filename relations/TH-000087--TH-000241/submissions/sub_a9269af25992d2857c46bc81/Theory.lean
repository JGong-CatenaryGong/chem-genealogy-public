/-
  Entry module for the conditional composition between TH-000087 (Franck–Condon
  Factors and Huang–Rhys Poisson Distribution, v3) and TH-000241
  (Herzberg–Teller Non-Condon Radiative Activation of a Dark State, v1).

  The main declaration `ChemRelation.Result` constructs the right-hand
  environment from the left-hand centered Poisson weights `Q = L (v - S)` and
  proves, using the left normalization/mean/variance identities and the right
  ensemble formula, that the right-hand mean radiative rate equals
  `C ‖b‖² L² S`, equivalently `C ‖b‖² L²` times the left mean and variance and
  `C ‖b‖² L² λ/(ħω)`.  It also proves strict positivity and a concrete witness
  at `S = 2`, `L = 1`, `C = 1`, `b = 1`, `μ₀ = 0`.

  This is a conditional composition under an explicit formal environment/scale
  convention, not a physical identification of the Franck–Condon vibrational
  distribution with a nuclear-coordinate distribution, and not a claim that the
  left Condon and right Condon-dark electronic transitions describe the same
  system.
-/
import Definitions
import Proofs
import Statements
