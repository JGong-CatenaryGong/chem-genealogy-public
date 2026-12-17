import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — CCR / Heisenberg uncertainty (TH-000156) vs Morse levels (TH-000185)

The composition compares the left state-level uncertainty product `σ_A σ_B`
with the right Morse adjacent spacing in its `D_e → ∞` harmonic limit.  The
shared scalar quantity is `ħ ω`: the left theory bounds it from below by the
Heisenberg inequality through `ħ`, while the right Morse spacing tends to it as
the anharmonicity vanishes.  No identification of the left bounded operators
with a Morse coordinate/momentum pair is asserted.
-/

noncomputable section

namespace ChemRelation

open CCR MORSE

/-- The harmonic-limit value of the Morse adjacent spacing: `ħ ω`. -/
def harmonicSpacing (hbar omega : ℝ) : ℝ := hbar * omega

end ChemRelation
