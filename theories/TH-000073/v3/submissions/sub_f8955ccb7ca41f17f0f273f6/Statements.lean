import Definitions

namespace KSDFT

def selfConsistent {n : ℕ} (lap : Orbital → Orbital) (ext : Density)
    (vj vxc : Density → Density) (rho : Density) (orb : Fin n → Orbital)
    (eps : Fin n → ℝ) : Prop := rho = density orb ∧ ∀ idx pos,
  hamiltonian lap ext vj vxc rho (orb idx) pos = (eps idx : ℂ) * orb idx pos

def minimizes (admissible : Density → Prop) (total : Density → ℝ) (rho : Density) : Prop :=
  admissible rho ∧ ∀ other, admissible other → total rho ≤ total other

end KSDFT
