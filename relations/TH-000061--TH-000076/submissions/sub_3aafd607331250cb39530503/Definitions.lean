import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Slater–Condon rules (TH-000061) vs Hellmann–Feynman (TH-000076)

The bridge treats a parameter-dependent many-electron Hamiltonian through the
diagonal Slater–Condon matrix element of one determinant `Φ_S`. The family
`scondEnergy h w S t = me (h t) (w t) S S` is exactly the determinant's
one- and two-electron energy at parameter `t`. The Hellmann–Feynman derivative
core identifies the derivative of a state energy with the expectation of the
operator derivative; Slater–Condon evaluates that expectation as the diagonal
matrix element with derivative integrals.
-/

noncomputable section

namespace ChemRelation

open SCOND
open ChemLean.Theory.HellmannFeynman
open scoped RealInnerProductSpace

/-- The diagonal Slater–Condon matrix element of a parameter-dependent
Hamiltonian on the determinant labelled by `S`. -/
noncomputable def scondEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (h : ℝ → ι → ι → ℝ) (w : ℝ → ι → ι → ι → ι → ℝ) (S : Finset ι) (t : ℝ) : ℝ :=
  SCOND.me (h t) (w t) S S

/-! ### Concrete one-determinant witness data -/

/-- One-electron integral family `h(t)_{pq} = t` on three spin orbitals. -/
noncomputable def witnessH : ℝ → Fin 3 → Fin 3 → ℝ := fun t _ _ => t

/-- Vanishing two-electron integral family for the witness. -/
def witnessW : ℝ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ _ _ _ _ => 0

/-- The one-determinant occupation set `{0}`. -/
def witnessS : Finset (Fin 3) := {0}

/-- The witness determinant energy family. -/
noncomputable def witnessEnergy (t : ℝ) : ℝ :=
  scondEnergy witnessH witnessW witnessS t

end ChemRelation
