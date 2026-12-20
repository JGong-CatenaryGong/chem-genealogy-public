import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — exact KS energy continuity (TH-000218) vs CI seam dichotomy (TH-000235)

The bridge specializes the CISEAM two-level Hamiltonian to the diagonal model
with coefficient functions `a(x) = S.energy x`, `b = 0`, `d = 0` on the nuclear
coordinate line `Q = ℝ`. The adiabatic gap is then `|S.energy x|`, and the seam
is exactly the zero set of the continuous KS fractional-charge energy curve.
-/

noncomputable section

namespace ChemRelation

open ChemLean.KSIPT
open ChemLean.KSIPT.ExactKSModel
open CISEAM

/-- The KS exact ground-state energy curve as a function on `Q = ℝ`. -/
def ksEnergy (S : ExactKSModel) : ℝ → ℝ := fun x => S.energy x

/-- The zero coefficient function used for both off-diagonal entries and the
lower diagonal entry of the diagonal specialization. -/
def zeroCoeff : ℝ → ℝ := fun _ => 0

/-- The CISEAM adiabatic gap of the diagonal specialization. -/
noncomputable def ksGap (S : ExactKSModel) (x : ℝ) : ℝ :=
  CISEAM.gap (ksEnergy S) zeroCoeff zeroCoeff x

/-- The CISEAM seam of the diagonal specialization, i.e. the zero set of the
KS energy curve. -/
noncomputable def ksSeam (S : ExactKSModel) : Set ℝ :=
  CISEAM.seam (ksEnergy S) zeroCoeff zeroCoeff

end ChemRelation
