import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Strickler–Berg (TH-000100) vs Morse oscillator (TH-000185)

The left endpoint models a broad vibronic band as finitely many components
with wavenumbers `nu : Fin N → ℝ` and an emission shape `F`, and defines the
inverse-cube spectral average `⟨ν̃⁻³⟩ = ∑ F_i ν_i⁻³ / ∑ F_i` and the
Strickler–Berg rate through it.

The right endpoint supplies the vibronic level structure of an anharmonic
oscillator: the transition energy between successive bound levels is
`MORSE.spacing ℏ ω D_e v = ε_{v+1} − ε_v = ℏω(1 − 2 x_e (v+1))`.

This file identifies the band components with the first two Morse transition
gaps (`morseBand`) and introduces the harmonic (equal-spacing) reference band
(`harmonicBand`).
-/

namespace ChemRelation

open scoped BigOperators

/-- Morse transition wavenumber between the levels `v` and `v+1`, i.e. the
energy gap `ε_{v+1} − ε_v = MORSE.spacing ℏ ω D_e v`. -/
noncomputable def morseNu (hbar omega De : ℝ) (v : ℕ) : ℝ :=
  MORSE.spacing hbar omega De v

/-- Two-component band built from the first two Morse transition gaps
(`v = 0` and `v = 1`). -/
noncomputable def morseBand (hbar omega De : ℝ) : Fin 2 → ℝ :=
  ![morseNu hbar omega De 0, morseNu hbar omega De 1]

/-- Flat spectral weights on the two-component band. -/
def flatW : Fin 2 → ℝ := ![1, 1]

/-- Harmonic (equal-spacing) reference band: both components at `ℏω`. -/
noncomputable def harmonicBand (hbar omega : ℝ) : Fin 2 → ℝ := ![hbar * omega, hbar * omega]

end ChemRelation
