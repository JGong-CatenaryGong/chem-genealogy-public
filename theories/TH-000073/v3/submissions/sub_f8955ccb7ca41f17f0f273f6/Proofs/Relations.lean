import Statements
import Mathlib.Tactic.Ring

namespace KSDFT

open scoped ComplexConjugate

theorem occupied_balance {n : ℕ} {lap : Orbital → Orbital} {ext rho : Density}
    {vj vxc : Density → Density} {orb : Fin n → Orbital} {eps : Fin n → ℝ}
    (hsc : selfConsistent lap ext vj vxc rho orb eps) (pos : Space) :
    (∑ idx, (eps idx : ℂ) * (Complex.normSq (orb idx pos) : ℂ)) =
      (∑ idx, (-(1 / 2 : ℂ) * lap (orb idx) pos) * conj (orb idx pos)) +
      ((ext pos + vj rho pos + vxc rho pos : ℝ) : ℂ) * (rho pos : ℂ) := by
  have point (idx : Fin n) := congrArg (fun value : ℂ => value * conj (orb idx pos))
    (hsc.2 idx pos).symm
  have weight : (rho pos : ℂ) = ∑ idx, (Complex.normSq (orb idx pos) : ℂ) := by
    rw [hsc.1]; simp [density]
  rw [weight, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro idx _
  simpa only [hamiltonian, add_mul, mul_assoc, Complex.mul_conj] using point idx

theorem potential_shift_iff {n : ℕ} (lap : Orbital → Orbital) (ext : Density)
    (vj vxc : Density → Density) (rho : Density) (orb : Fin n → Orbital)
    (eps : Fin n → ℝ) (shift : ℝ) :
    selfConsistent lap ext vj (fun dens pos => vxc dens pos + shift) rho orb
      (fun idx => eps idx + shift) ↔ selfConsistent lap ext vj vxc rho orb eps := by
  have residual (idx : Fin n) (pos : Space) :
      hamiltonian lap ext vj (fun dens pt => vxc dens pt + shift) rho (orb idx) pos -
        ((eps idx + shift : ℝ) : ℂ) * orb idx pos =
      hamiltonian lap ext vj vxc rho (orb idx) pos - (eps idx : ℂ) * orb idx pos := by
    simp only [hamiltonian, Complex.ofReal_add]
    ring
  constructor <;> rintro ⟨hrho, heig⟩ <;> refine ⟨hrho, fun idx pos => sub_eq_zero.mp ?_⟩
  · rw [← residual, heig idx pos, sub_self]
  · rw [residual, heig idx pos, sub_self]

theorem ground_energy_bound {n : ℕ} {lap : Orbital → Orbital} {ext rho : Density}
    {vj vxc : Density → Density} {orb : Fin n → Orbital} {eps : Fin n → ℝ}
    (kin hartree xc : Density → ℝ) (admissible : Density → Prop)
    (hsc : selfConsistent lap ext vj vxc rho orb eps)
    (hmin : minimizes admissible (fun dens => (energy kin hartree xc ext dens).val) rho)
    {other : Density} (hok : admissible other) :
    (energy kin hartree xc ext (density orb)).val ≤ (energy kin hartree xc ext other).val := by
  rw [← hsc.1]
  exact hmin.2 other hok

theorem nonzero_fixed_point : ∃ (rho : Density) (orb : Fin 1 → Orbital),
    selfConsistent (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      rho orb (fun _ => 0) ∧ rho (fun _ => 0) ≠ 0 := by
  refine ⟨fun _ => 1, fun _ _ => 1, ⟨?_, ?_⟩, one_ne_zero⟩
  · funext pos; simp [density]
  · intro idx pos; simp [hamiltonian]

end KSDFT
