import Definitions
import Statements
import Proofs

/-!
# Structural Identifiability of an Ordered Two-Exponential Fluorescence Decay
(TH-000233, DECAYID)

This theory formalizes the ideal time-resolved fluorescence trace
$$I(t) = a_f e^{-\lambda_f t} + a_s e^{-\lambda_s t}, \qquad t \ge 0,$$
with positive amplitudes `a_f, a_s > 0` and strictly ordered positive rates
`\lambda_f > \lambda_s > 0`.

The main theorem `DECAYID.main_uniqueness` shows that the complete noiseless
trace on `t >= 0` uniquely determines the ordered quadruple
`(a_f, a_s, \lambda_f, \lambda_s)`: two admissible ordered two-exponential
representations with the same trace are identical.  The proof follows the
card's identification route:

* `DECAYID.slow_amplitude_limit` identifies the slow amplitude through
  `e^{\lambda_s t} I(t) -> a_s`;
* `DECAYID.log_derivative_limit` identifies the slow rate through
  `-I'(t)/I(t) -> \lambda_s`;
* `DECAYID.slow_rate_eq` and `DECAYID.slow_amplitude_eq` show that two
  representations of the same trace share the slow rate and slow amplitude;
* `DECAYID.fast_component_eq`, `DECAYID.fast_params_eq`, and
  `DECAYID.components_eq` identify the residual fast component and its
  amplitude and rate.

This result identifies mathematical components only.  It does not prove that
the two components correspond to two chemical species; such an assignment
requires additional spectral or mechanistic evidence, which is outside this
ideal theorem.  Finite acquisition windows, noise, background,
instrument-response convolution, and spectral overlap are also outside the
scope of this formalization.

The intensity unit/reference convention reuses the shared kernel record
`ChemLean.Kernel.QuantityConvention` via `DECAYID.intensityConvention`.
-/
