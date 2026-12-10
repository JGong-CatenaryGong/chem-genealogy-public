/-
Formalization package for TH-000066 (CICOUNT).
Full-CI singlet configuration-space dimension: definitions.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.Basic

namespace CICOUNT

/-- Electron number of a closed-shell singlet with `m` doubly occupied spatial orbitals. -/
def nElectrons (m : Nat) : Nat := 2 * m

/-- The factorial closed form of the singlet CSF count, valued in `Rat`. -/
def csfDimensionFactorial (K m : Nat) : Rat :=
  ((K.factorial : Rat) * ((K + 1).factorial : Rat)) /
    ((m.factorial : Rat) * ((m + 1).factorial : Rat) * ((K - m).factorial : Rat) *
      ((K - m + 1).factorial : Rat))

/-- The binomial closed form of the singlet CSF count, valued in `Rat`. -/
def csfDimensionBinomial (K m : Nat) : Rat :=
  (1 / ((K : Rat) + 1)) * (((K + 1).choose m : Rat) * (((K + 1).choose (m + 1) : Rat)))

/-- The number of closed-shell determinants with `m` doubly occupied orbitals out of `K`. -/
def closedShellCount (K m : Nat) : Nat := K.choose m

/-- The minimal admissible number of spatial orbitals in the model. -/
def minOrbitals : Nat := 1

end CICOUNT
