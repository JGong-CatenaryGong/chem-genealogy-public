import Proofs

/-!
# Hohenberg–Kohn external-potential uniqueness: card statements

Thin wrappers restating the results of `Proofs.lean` in the shape of the theory
card: the ground-state density determines the external potential up to an additive
constant, the potential-dependent part of the energy is a functional of the density,
and a constant potential shift changes only the energy.
-/

namespace HK.Card

open scoped BigOperators

variable {X : Type*} [Fintype X]

omit [Fintype X] in
/-- Card claim (uniqueness): two external potentials that share one nonvanishing
amplitude solving both eigenvalue problems differ by the constant energy gap. -/
theorem card_hk_potential_unique (G : Amplitude X → X → ℝ) (va vb : Potential X)
    (Ea Eb : ℝ) (φ : Amplitude X) (hφ : ∀ x, φ x ≠ 0)
    (ha : EigenPair G va Ea φ) (hb : EigenPair G vb Eb φ) :
    ∀ x, va x - vb x = Ea - Eb :=
  potential_const_of_eigenpair G va vb Ea Eb φ hφ ha hb

omit [Fintype X] in
/-- Card claim (determines the potential up to a constant): the potential difference
is an additive constant, so the Hamiltonian is fixed up to that constant. -/
theorem card_hk_differ_by_constant (G : Amplitude X → X → ℝ) (va vb : Potential X)
    (Ea Eb : ℝ) (φ : Amplitude X) (hφ : ∀ x, φ x ≠ 0)
    (ha : EigenPair G va Ea φ) (hb : EigenPair G vb Eb φ) :
    DifferByConstant va vb :=
  hk_potential_const G va vb Ea Eb φ hφ ha hb

/-- Card claim (density functional): the potential-dependent part of the energy
difference depends on the density only. -/
theorem card_hk_energy_functional (F : Amplitude X → ℝ) (va vb : Potential X)
    (φa φb : Amplitude X) (hd : density φa = density φb) :
    energy F va φa - energy F vb φa = energy F va φb - energy F vb φb :=
  energy_difference_density_only F va vb φa φb hd

/-- Card claim (nondegeneracy): two ground states with the same density coincide. -/
theorem card_hk_ground_states_coincide (F : Amplitude X → ℝ) (va vb : Potential X)
    (φa φb : Amplitude X) (huniq : UniqueGround F)
    (ha : IsGround F va φa) (hb : IsGround F vb φb) (hd : density φa = density φb) :
    φa = φb :=
  ground_states_coincide F va vb φa φb huniq ha hb hd

/-- Card claim (additive constant): shifting the potential by a constant `c` shifts
the energy by `c · N` and leaves the density unchanged. -/
theorem card_hk_energy_shift (F : Amplitude X → ℝ) (va vb : Potential X)
    (φ : Amplitude X) (c : ℝ) (h : ∀ x, va x = vb x + c) :
    energy F va φ = energy F vb φ + c * ∑ x, density φ x :=
  energy_shift_of_potential_shift F va vb φ c h

/-- Card claim (variational mechanism): the sandwich inequality is tight for two
ground states with equal density. -/
theorem card_hk_sandwich (F : Amplitude X → ℝ) (va vb : Potential X)
    (φa φb : Amplitude X) (ha : IsGround F va φa) (hb : IsGround F vb φb)
    (hd : density φa = density φb) :
    energy F va φa = energy F va φb ∧ energy F vb φb = energy F vb φa :=
  sandwich F va vb φa φb ha hb hd

/-- Numeric witness: a constant potential shift of `-3` on a two-point grid with
uniform unit density shifts the energy by exactly `-3 · 2`. -/
theorem witness_shift_energy :
    energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => (2 : ℝ)) (fun _ => 1)
      - energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => (5 : ℝ)) (fun _ => 1)
      = (-3 : ℝ) * ∑ _x : Fin 2, (1 : ℝ) :=
  HK.witness_shift_energy

/-- Nontriviality check: the equal-density hypothesis is essential — with different
densities the energy differences differ (`3 ≠ 2`). -/
theorem card_witness_density_necessary :
    (energy (fun _ : Amplitude (Fin 2) => 0) (fun x => 1 + (x : ℝ)) (fun _ => 1)
      - energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => 0) (fun _ => 1))
    ≠ (energy (fun _ : Amplitude (Fin 2) => 0) (fun x => 1 + (x : ℝ)) (fun x => (x : ℝ))
      - energy (fun _ : Amplitude (Fin 2) => 0) (fun _ => 0) (fun x => (x : ℝ))) :=
  HK.witness_density_hypothesis_necessary

end HK.Card
