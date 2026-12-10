/-
  ChemLean — TH-000143 Structure-Factor Pair Cancellation and Systematic Absences.

  Statements module: the two selection rules of the card in one combined statement.
-/
import Proofs

namespace StructureFactor

/-- Main statement of the card: for identical atoms with nonzero real atomic scattering
factor, (i) a body-centred translation `(1/2,1/2,1/2)` extinguishes the reflection exactly
when `h + k + l` is odd, and (ii) the three face-centring translations `(0,1/2,1/2)`,
`(1/2,0,1/2)`, `(1/2,1/2,0)` leave a nonvanishing reflection exactly when `h`, `k`, `l` are
all even or all odd. -/
theorem systematic_absences (f : ℝ) (hf : f ≠ 0) :
    (∀ h k l : ℤ, pairAmplitude f (bodyPhase h k l) = 0 ↔ Odd (h + k + l)) ∧
      (∀ h k l : ℤ, facePresent f h k l ↔
        ((Even h ∧ Even k ∧ Even l) ∨ (Odd h ∧ Odd k ∧ Odd l))) :=
  ⟨fun h k l => body_absence_iff hf h k l,
    fun h k l => face_present_iff hf h k l⟩

end StructureFactor
