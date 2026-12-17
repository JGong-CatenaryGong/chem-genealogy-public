import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Franck–Condon Poisson factors (TH-000087) vs Fano lineshape (TH-000105)

Both endpoint theories define a nonnegative intensity as a function of a single
dimensionless parameter:

* the left endpoint `FCPOIS.fcIntensity S v = e^{−S} S^v / v!` is the Poisson
  Franck–Condon weight for final vibrational quantum number `v : ℕ`;
* the right endpoint `FANO.profile D q ε = D² (q+ε)²/(1+ε²)` is the
  continuum-normalised single-resonance Fano lineshape in the reduced energy
  `ε : ℝ`.

The bridge definitions below expose the common algebraic fact that both
intensities are **squares of amplitudes**:
`FCPOIS.fcIntensity S v = fcAmp S v ^ 2` (for `0 ≤ S`) and
`FANO.profile D q ε = D² · fanoShape q ε = D² · fanoAmp q ε ^ 2`.
-/

namespace ChemRelation

open scoped BigOperators

/-- Modulus-squared amplitude of the Poisson weight:
`fcAmp S v = e^{−S/2} sqrt(S^v / v!)`, so `FCPOIS.fcIntensity S v = fcAmp S v ^ 2`
for `0 ≤ S`. -/
noncomputable def fcAmp (S : ℝ) (v : ℕ) : ℝ :=
  Real.exp (-(S / 2)) * Real.sqrt (S ^ v / (Nat.factorial v : ℝ))

/-- Fano amplitude `(q + ε) / sqrt(1 + ε²)`. -/
noncomputable def fanoAmp (q eps : ℝ) : ℝ :=
  (q + eps) / Real.sqrt (1 + eps ^ 2)

/-- Squared Fano amplitude `(q + ε)²/(1 + ε²) = F_q(ε)/D²`. -/
noncomputable def fanoShape (q eps : ℝ) : ℝ := (fanoAmp q eps) ^ 2

end ChemRelation
