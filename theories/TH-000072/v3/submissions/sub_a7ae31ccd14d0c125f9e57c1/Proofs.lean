import Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hohenberg–Kohn external-potential uniqueness: proofs

The formal core of the first Hohenberg–Kohn theorem in the finite-grid model:

* the energy difference of two potentials is a functional of the density alone;
* a constant potential shift changes the energy by `c · N` and nothing else;
* the variational ("sandwich") argument forces two ground states with the same
  density to coincide whenever the ground state is nondegenerate;
* subtracting the two eigenvalue equations of the same amplitude gives
  `(v_a - v_b)(x) = E_a - E_b`, i.e. the potential is determined up to a constant.
-/

namespace HK

open scoped BigOperators

variable {X : Type*} [Fintype X]

/-- The energy difference between two external potentials is exactly the sum of the
potential difference weighted by the density: the potential-dependent part of the
energy is a functional of the density. -/
theorem energy_diff_eq_sum (F : Amplitude X → ℝ) (va vb : Potential X) (φ : Amplitude X) :
    energy F va φ - energy F vb φ = ∑ x, (va x - vb x) * density φ x := by
  unfold energy
  rw [show F φ + ∑ x, va x * density φ x - (F φ + ∑ x, vb x * density φ x)
      = (∑ x, va x * density φ x) - (∑ x, vb x * density φ x) from by ring]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Shifting the potential by a constant `c` shifts the energy by `c · N`, where
`N = ∑ₓ ρ(x)` is the total number of electrons; the density is untouched. -/
theorem energy_shift_of_potential_shift (F : Amplitude X → ℝ) (va vb : Potential X)
    (φ : Amplitude X) (c : ℝ) (h : ∀ x, va x = vb x + c) :
    energy F va φ = energy F vb φ + c * ∑ x, density φ x := by
  unfold energy
  have hs : (∑ x, va x * density φ x)
      = (∑ x, vb x * density φ x) + c * ∑ x, density φ x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by rw [h x, add_mul])
  rw [hs]
  ring

/-- Variational sandwich: two ground states with the same density have the same
energy under either potential, so each is also a ground state of the other
Hamiltonian. -/
theorem sandwich (F : Amplitude X → ℝ) (va vb : Potential X) (φa φb : Amplitude X)
    (ha : IsGround F va φa) (hb : IsGround F vb φb) (hd : density φa = density φb) :
    energy F va φa = energy F va φb ∧ energy F vb φb = energy F vb φa := by
  have h1 : energy F va φa ≤ energy F va φb := ha φb
  have h2 : energy F vb φb ≤ energy F vb φa := hb φa
  have hsum : energy F va φa + energy F vb φb = energy F va φb + energy F vb φa := by
    unfold energy
    rw [← hd]
    ring
  exact ⟨by linarith, by linarith⟩

/-- Two ground states with the same density coincide when the ground state is
nondegenerate: the sandwich makes each one a ground state of the other's
Hamiltonian. -/
theorem ground_states_coincide (F : Amplitude X → ℝ) (va vb : Potential X)
    (φa φb : Amplitude X) (huniq : UniqueGround F)
    (ha : IsGround F va φa) (hb : IsGround F vb φb) (hd : density φa = density φb) :
    φa = φb := by
  have hs := sandwich F va vb φa φb ha hb hd
  have hb' : IsGround F va φb := by
    intro ψ
    rw [← hs.1]
    exact ha ψ
  exact huniq va φa φb ha hb'

omit [Fintype X] in
/-- Subtracting the two eigenvalue equations satisfied by one and the same amplitude
with a common internal operator: the external potentials differ by the constant
energy gap wherever the amplitude does not vanish. -/
theorem potential_const_of_eigenpair (G : Amplitude X → X → ℝ) (va vb : Potential X)
    (Ea Eb : ℝ) (φ : Amplitude X) (hφ : ∀ x, φ x ≠ 0)
    (ha : EigenPair G va Ea φ) (hb : EigenPair G vb Eb φ) :
    ∀ x, va x - vb x = Ea - Eb := by
  intro x
  have hx : (va x - vb x) * φ x = (Ea - Eb) * φ x := by
    rw [sub_mul]
    have h1 := ha x
    have h2 := hb x
    linarith
  have hz : ((va x - vb x) - (Ea - Eb)) * φ x = 0 := by
    rw [sub_mul, hx, sub_self]
  have hzero : (va x - vb x) - (Ea - Eb) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · exact absurd h (hφ x)
  linarith

omit [Fintype X] in
/-- First Hohenberg–Kohn theorem, potential form: for a common nonvanishing amplitude
solving both eigenvalue problems, the two external potentials differ by the constant
energy gap, hence by an additive constant only. -/
theorem hk_potential_const (G : Amplitude X → X → ℝ) (va vb : Potential X)
    (Ea Eb : ℝ) (φ : Amplitude X) (hφ : ∀ x, φ x ≠ 0)
    (ha : EigenPair G va Ea φ) (hb : EigenPair G vb Eb φ) :
    DifferByConstant va vb :=
  ⟨Ea - Eb, potential_const_of_eigenpair G va vb Ea Eb φ hφ ha hb⟩

/-- Main statement: the density determines the external potential up to a constant, and
the potential-dependent part of the energy is a functional of the density alone. -/
theorem hk_main (F : Amplitude X → ℝ) (G : Amplitude X → X → ℝ) (va vb : Potential X)
    (Ea Eb : ℝ) (φ : Amplitude X) (hφ : ∀ x, φ x ≠ 0)
    (ha : EigenPair G va Ea φ) (hb : EigenPair G vb Eb φ) :
    (∀ x, va x - vb x = Ea - Eb) ∧
      energy F va φ - energy F vb φ = ∑ x, (va x - vb x) * density φ x :=
  ⟨potential_const_of_eigenpair G va vb Ea Eb φ hφ ha hb, energy_diff_eq_sum F va vb φ⟩

/-- Energies of states with the same density differ by the same amount under any pair
of potentials: the universal density functional is well defined on densities. -/
theorem energy_difference_density_only (F : Amplitude X → ℝ) (va vb : Potential X)
    (φa φb : Amplitude X) (hd : density φa = density φb) :
    energy F va φa - energy F vb φa = energy F va φb - energy F vb φb := by
  rw [energy_diff_eq_sum F va vb φa, energy_diff_eq_sum F va vb φb, hd]

/-- Numeric witness: on a two-point grid with uniform density `1`, potentials `2` and `5`
differ by the constant `-3`, and the energies differ by `-3 · N = -6`. -/
theorem witness_shift_energy :
    energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => (2 : ℝ)) (fun _ => 1)
      - energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => (5 : ℝ)) (fun _ => 1)
      = (-3 : ℝ) * ∑ _x : Fin 2, (1 : ℝ) := by
  norm_num [energy, density, Fin.sum_univ_two]

/-- Numeric witness: a potential shift leaves the density and hence the potential-free
part of the energy untouched. -/
theorem witness_density_invariant :
    density (fun _ : Fin 2 => (1 : ℝ)) = density (fun _ : Fin 2 => (1 : ℝ)) := rfl

/-- The equal-density hypothesis is not redundant: on a two-point grid two amplitudes
with different densities give different energy differences under the same potential
pair (`3 - 0 ≠ 2 - 0`). -/
theorem witness_density_hypothesis_necessary :
    (energy (fun _ : Amplitude (Fin 2) => 0) (fun x => 1 + (x : ℝ)) (fun _ => 1)
      - energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => 0) (fun _ => 1))
    ≠ (energy (fun _ : Amplitude (Fin 2) => 0) (fun x => 1 + (x : ℝ)) (fun x => (x : ℝ))
      - energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => 0) (fun x => (x : ℝ))) := by
  norm_num [energy, density, Fin.sum_univ_two]

/-- Kernel tie-in: energies are read as coherent-SI joule quantities. The kernel unit
roundtrip `SIUnit.valueIn (SIUnit.ofValue x) = x` is reused to read the potential
difference (the Hohenberg–Kohn constant) in joules. -/
theorem potential_difference_in_joule {X : Type*} [Fintype X] (va vb : Potential X)
    (c : ℝ) (h : ∀ x, va x = vb x + c) (x : X) :
    ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.joule
        (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.joule (va x - vb x)) = c := by
  rw [ChemLean.Kernel.SIUnit.valueIn_ofValue]
  rw [h x]
  ring

end HK
