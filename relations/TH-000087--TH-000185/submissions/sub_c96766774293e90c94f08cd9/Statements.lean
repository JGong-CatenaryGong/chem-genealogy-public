import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

open Filter
open scoped BigOperators Topology

/-- Exact decomposition: the Morse level is the harmonic level minus its
anharmonic shift. -/
def energyDecompositionStatement : Prop :=
  ∀ (hbar omega De : ℝ) (v : ℕ),
    MORSE.epsMorse hbar omega De v
      = harmonicEnergy hbar omega v - (harmonicEnergy hbar omega v) ^ 2 / (4 * De)

/-- Exact factorization of the Morse spacing by the anharmonicity factor. -/
def spacingFactorStatement : Prop :=
  ∀ (hbar omega De : ℝ) (v : ℕ),
    MORSE.spacing hbar omega De v
      = harmonicSpacing hbar omega *
          (1 - 2 * MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1))

/-- The Morse spacing is the harmonic constant spacing iff the anharmonicity
vanishes. -/
def spacingHarmonicIffStatement : Prop :=
  ∀ (hbar omega De : ℝ), hbar * omega ≠ 0 → ∀ v : ℕ,
    MORSE.spacing hbar omega De v = harmonicSpacing hbar omega ↔
      MORSE.anharmonicity hbar omega De = 0

/-- For a finite well depth the Morse spacing is strictly below `ℏω₀`:
the ladder is anharmonic. -/
def spacingStrictStatement : Prop :=
  ∀ (hbar omega De : ℝ), 0 < hbar → 0 < omega → 0 < De → ∀ v : ℕ,
    MORSE.spacing hbar omega De v < harmonicSpacing hbar omega

/-- Limit `D_e → ∞`: the Morse levels converge to the harmonic ladder `ℏω(v+½)`. -/
def energyLimitStatement : Prop :=
  ∀ (hbar omega : ℝ) (v : ℕ),
    Tendsto (fun De : ℝ => MORSE.epsMorse hbar omega De v) atTop
      (𝓝 (harmonicEnergy hbar omega v))

/-- Limit `D_e → ∞`: the Morse spacing converges to the constant harmonic
spacing `ℏω`. -/
def spacingLimitStatement : Prop :=
  ∀ (hbar omega : ℝ) (v : ℕ),
    Tendsto (fun De : ℝ => MORSE.spacing hbar omega De v) atTop
      (𝓝 (harmonicSpacing hbar omega))

/-- Limit `D_e → ∞` at fixed `a`, `μ`: every vibrational quantum number is
bound, so the finite Morse ladder exhausts `ℕ` (the infinite harmonic ladder). -/
def boundExhaustionStatement : Prop :=
  ∀ (mu a hbar : ℝ), 0 < mu → 0 < a → 0 < hbar → ∀ v : ℕ,
    ∃ D0 : ℝ, ∀ De ≥ D0, v ∈ MORSE.boundSet (MORSE.lambdaParam mu De a hbar)

/-- The FCPOIS Poisson intensities: mean and variance both equal `S`
(reused from the left endpoint). -/
def fcMomentsStatement : Prop :=
  ∀ M : FCPOIS.DisplacedEqualFrequencyModel,
    (∑' v : ℕ, (v : ℝ) * M.intensity v = M.S) ∧
    (∑' v : ℕ, ((v : ℝ) - M.S) ^ 2 * M.intensity v = M.S)

/-- Composition with the FCPOIS model: at the model's own frequency `M.ω` and
reduced Planck constant `M.hbar`, the Morse ladder converges to the harmonic
ladder of the model as `D_e → ∞`. -/
def modelHarmonicLimitStatement : Prop :=
  ∀ (M : FCPOIS.DisplacedEqualFrequencyModel) (v : ℕ),
    Tendsto (fun De : ℝ => MORSE.epsMorse M.hbar M.ω De v) atTop
      (𝓝 (harmonicEnergy M.hbar M.ω v))

/-- Composite relation result. -/
def ResultStatement : Prop :=
  energyDecompositionStatement ∧ spacingFactorStatement ∧
  spacingHarmonicIffStatement ∧ spacingStrictStatement ∧
  energyLimitStatement ∧ spacingLimitStatement ∧
  boundExhaustionStatement ∧ fcMomentsStatement ∧ modelHarmonicLimitStatement

end ChemRelation
