import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

open scoped BigOperators

/-- The Morse transition gaps used as band wavenumbers are positive (bound
region `x_e < 1/4`). -/
def morseBandPosStatement : Prop :=
  ∀ (hbar omega De : ℝ), 0 < hbar → 0 < omega → 0 < De →
    MORSE.anharmonicity hbar omega De < 1 / 4 →
    SB.BandWavenumbers (morseBand hbar omega De)

/-- Exact form of the two-component spectral average built from the first two
Morse transition gaps. -/
def morseBandAvgStatement : Prop :=
  ∀ (hbar omega De : ℝ),
    SB.avgInvCube (morseBand hbar omega De) flatW
      = (((morseNu hbar omega De 0) ^ 3)⁻¹ + ((morseNu hbar omega De 1) ^ 3)⁻¹) / 2

/-- The harmonic reference band has spectral average `(ℏω)⁻³`. -/
def harmonicBandAvgStatement : Prop :=
  ∀ (hbar omega : ℝ), hbar * omega ≠ 0 →
    SB.avgInvCube (harmonicBand hbar omega) flatW = ((hbar * omega) ^ 3)⁻¹

/-- Strict anharmonic shift: for `x_e > 0` the Morse band's spectral average
exceeds the harmonic value `(ℏω)⁻³`. -/
def morseBandShiftStatement : Prop :=
  ∀ (hbar omega De : ℝ), 0 < hbar → 0 < omega → 0 < De →
    0 < MORSE.anharmonicity hbar omega De →
    MORSE.anharmonicity hbar omega De < 1 / 4 →
    ((hbar * omega) ^ 3)⁻¹ < SB.avgInvCube (morseBand hbar omega De) flatW

/-- The Morse band's spectral average equals the harmonic value iff the
anharmonicity vanishes. -/
def morseBandHarmonicIffStatement : Prop :=
  ∀ (hbar omega De : ℝ), 0 < hbar → 0 < omega → 0 < De →
    0 ≤ MORSE.anharmonicity hbar omega De →
    MORSE.anharmonicity hbar omega De < 1 / 4 →
    (SB.avgInvCube (morseBand hbar omega De) flatW = ((hbar * omega) ^ 3)⁻¹ ↔
      MORSE.anharmonicity hbar omega De = 0)

/-- Consequence for the Strickler–Berg rate: the anharmonic Morse band has a
strictly smaller SB rate than the harmonic reference band (SB's own
antitonicity in the spectral average). -/
def sbRateShiftStatement : Prop :=
  ∀ (kappa n gl gu b hbar omega De : ℝ), 0 < kappa → 0 < n → 0 < gl → 0 < gu → 0 < b →
    0 < hbar → 0 < omega → 0 < De →
    0 < MORSE.anharmonicity hbar omega De →
    MORSE.anharmonicity hbar omega De < 1 / 4 →
    SB.sbRate kappa n gl gu (SB.avgInvCube (morseBand hbar omega De) flatW) b <
      SB.sbRate kappa n gl gu ((hbar * omega) ^ 3)⁻¹ b

/-- Harmonic limit `D_e → ∞`: the Morse band's spectral average converges to
the harmonic value `(ℏω)⁻³`. -/
def morseBandLimitStatement : Prop :=
  ∀ (hbar omega : ℝ), 0 < hbar → 0 < omega →
    Filter.Tendsto (fun De : ℝ => SB.avgInvCube (morseBand hbar omega De) flatW)
      Filter.atTop (nhds ((hbar * omega) ^ 3)⁻¹)

/-- Reuse of the left endpoint's band identity on the Morse band with constant
transition moment. -/
def bandIdentityStatement : Prop :=
  ∀ (kappa n gl gu g hbar omega De : ℝ), 0 < hbar → 0 < omega → 0 < De →
    MORSE.anharmonicity hbar omega De < 1 / 4 →
    SB.bandRate kappa n gl gu (morseBand hbar omega De)
        (SB.constMomentShape (morseBand hbar omega De)) (fun _ => g)
      = ∑ i, SB.lineRate kappa n gl gu g (morseBand hbar omega De i)

/-- Composite relation result. -/
def ResultStatement : Prop :=
  morseBandPosStatement ∧ morseBandAvgStatement ∧ harmonicBandAvgStatement ∧
  morseBandShiftStatement ∧ morseBandHarmonicIffStatement ∧ sbRateShiftStatement ∧
  morseBandLimitStatement ∧ bandIdentityStatement

end ChemRelation
