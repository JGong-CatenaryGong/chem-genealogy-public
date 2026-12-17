/-
ChemRelation — bridge vocabulary for the TH-000076 (Hellmann–Feynman Theorem)
↔ TH-000185 (Morse Oscillator Energy Spectrum and Anharmonic Level Spacing)
relation study.

The only cross-theory object needed below is the Morse ground-level curve
along the well depth `D_e`, with the remaining Morse parameters fixed at the
right artifact's concrete witness values `a = μ = ħ = 1`, `v = 0`, together
with the predicate that identifies this curve with the eigenvalue curve of a
Hellmann–Feynman configuration near a parameter value.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- The Morse ground-level curve along the well depth `D_e`, with
`a = μ = ħ = 1` and `v = 0`:
`D_e ↦ MORSE.epsMorse 1 (MORSE.omega0 D_e 1 1) D_e 0`. -/
def MorseGroundCurve : ℝ → ℝ :=
  fun D : ℝ => MORSE.epsMorse 1 (MORSE.omega0 D 1 1) D 0

/-- Bridge predicate **BR-ID** (candidate identification):

near `lam`, the eigenvalue curve `M.E n` of a Hellmann–Feynman configuration
`M` (left interface) coincides with the Morse ground-level curve
`MorseGroundCurve` (right interface). -/
def IdentifiesMorseGroundCurve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (M : ChemLean.Theory.HellmannFeynman.HellmannFeynmanConfiguration H)
    (n : ℕ) (lam : ℝ) : Prop :=
  M.E n =ᶠ[nhds lam] MorseGroundCurve

end

end ChemRelation
