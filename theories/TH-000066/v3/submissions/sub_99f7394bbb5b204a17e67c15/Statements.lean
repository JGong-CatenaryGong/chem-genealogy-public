/-
Formalization package for TH-000066 (CICOUNT).
Machine-checkable card layer for the full-CI singlet configuration-space dimension.
-/
import Proofs

namespace CICOUNT
namespace Card

/-- Closed form of the singlet full-CI configuration count. -/
theorem card_csf_closed_form (K m : Nat) (hK : 1 <= K) (hm : m <= K) :
    csfDimensionFactorial K m = csfDimensionBinomial K m :=
  csfDimension_eq K m hK hm

/-- Particle-hole symmetry of the count. -/
theorem card_csf_symmetry (K m : Nat) (hm : m <= K) :
    csfDimensionFactorial K m = csfDimensionFactorial K (K - m) :=
  csfDimensionFactorial_symm K m hm

/-- Two orbitals, one electron pair: three singlet CSFs. -/
theorem card_csf_two_one : csfDimensionBinomial 2 1 = 3 := csfDimension_two_one

/-- Three orbitals, one electron pair: six singlet CSFs. -/
theorem card_csf_three_one : csfDimensionBinomial 3 1 = 6 := csfDimension_three_one

/-- Five orbitals, one electron pair: fifteen singlet CSFs. -/
theorem card_csf_five_one : csfDimensionBinomial 5 1 = 15 := csfDimension_five_one

/-- The fully occupied closed-shell determinant is unique. -/
theorem card_closed_shell_full (K : Nat) : closedShellCount K K = 1 := closedShell_full K

/-- Witness: the factorial form of the count evaluates to three for two orbitals and one pair. -/
theorem witness_csf_two_one : csfDimensionFactorial 2 1 = 3 :=
  csfDimensionFactorial_two_one

/-- Witness: particle-hole symmetry holds non-vacuously at three orbitals and one pair. -/
theorem witness_csf_three_symm : csfDimensionFactorial 3 1 = csfDimensionFactorial 3 2 :=
  csfDimensionFactorial_three_symm

end Card
end CICOUNT
