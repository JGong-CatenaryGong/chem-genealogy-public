import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Franck–Condon Poisson model (TH-000087) vs Morse oscillator (TH-000185)

The left endpoint (FCPOIS) is the displaced, equal-frequency **harmonic**
model: it needs two harmonic surfaces of the same angular frequency `ω` and
gives Poisson Franck–Condon intensities `P_v = e^{-S} S^v / v!`, with mean
and variance equal to the Huang–Rhys factor `S`.

The right endpoint (MORSE) is an **anharmonic** ladder: harmonic frequency
`ω₀`, anharmonicity `x_e = ħω₀/(4 D_e)`, energies
`ε_v = ħω₀(v+½) − (ħω₀(v+½))²/(4 D_e)` and spacings
`ħω₀(1 − 2 x_e (v+1))`.

This file introduces the harmonic ladder objects that form the bridge:
`harmonicEnergy ℏ ω v = ℏω(v+½)` (equal-spacing levels) and
`harmonicSpacing ℏ ω = ℏω` (constant spacing), i.e. the `x_e = 0` limit of
the Morse ladder that the FCPOIS model presupposes.
-/

namespace ChemRelation

open Filter
open scoped BigOperators Topology

/-- Harmonic, equally spaced level `ℏω (v + 1/2)`. -/
noncomputable def harmonicEnergy (hbar omega : ℝ) (v : ℕ) : ℝ :=
  hbar * omega * ((v : ℝ) + 1 / 2)

/-- Constant harmonic spacing `ℏω`. -/
noncomputable def harmonicSpacing (hbar omega : ℝ) : ℝ :=
  hbar * omega

end ChemRelation
