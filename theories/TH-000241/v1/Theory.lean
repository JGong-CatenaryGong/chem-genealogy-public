import Definitions
import Statements
import Proofs

/-!
# Herzberg–Teller Non-Condon Radiative Activation of a Dark State (TH-000241)

This artifact formalizes the first-order Herzberg–Teller transition-dipole
model in one active nuclear coordinate `Q`.  For fixed electronic states and a
fixed proportionality constant `C > 0`, the truncated dipole is

  μ(Q) = μ₀ + Q • b,

and the first-order radiative rate is `k_r(Q) = C ‖μ(Q)‖²`.  In the Condon-dark
case `μ₀ = 0`, it becomes `k_r(Q) = C ‖b‖² Q²`, so `b ≠ 0` and `Q ≠ 0` imply
`k_r(Q) > 0`.

For a zero-mean nuclear-coordinate environment with variance `σ²`, the artifact
proves `⟨k_r⟩ = C ‖b‖² σ²`; hence two environments that share the same
electronic model but have different variances have different mean radiative
rates.  The electronic-state parameters `(C, μ₀, b)` are fixed, so no new
chemical species is introduced.

The model covers only the first-order truncation.  Higher-order non-Condon
terms, state mixing beyond the single effective vector `b`, the sign of an
aggregation-induced variance change, and nonradiative rates are not asserted.
-/
