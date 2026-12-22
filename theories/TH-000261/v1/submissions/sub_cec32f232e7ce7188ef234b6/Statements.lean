import Proofs

/-!
# Statements for the electron-nuclear attraction energy (TH-000261)

The primary result `VNE.vne_main` bundles the three card-level facts:

1. the spin-summed 1-RDM diagonal gives the sum over spins of the Coulomb
   integrals (the formal implicit spin summation);
2. for nonnegative nuclear charges and a nonnegative spin-summed density the
   attraction energy is nonpositive;
3. the energy functional depends only on the diagonal of the 1-RDM.

The single-determinant corollary `VNE.slater_main` connects the result to the
accepted 1-RDM theory of a single Slater determinant (TH-000263): the energy
reduces to the negative sum of the occupied-orbital Coulomb integrals.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace VNE

/-- Primary theorem: the electron-nuclear attraction energy from a spin-summed
first-order reduced density matrix. -/
theorem vne_main
    {ι Γ : Type*} [Fintype ι] [Fintype Γ]
    (nuclei : ι → Nucleus) (γ : Γ → Kernel)
    (hZ : ∀ a, 0 ≤ (nuclei a).charge)
    (hρ : ∀ σ x, 0 ≤ (γ σ x x).re)
    (hI : ∀ a σ, Integrable
      (fun x : Space => (γ σ x x).re * coulombKernel (nuclei a).position x)
      volume) :
    (vneOfKernel nuclei (spinSummedKernel γ) =
      -∑ a, (nuclei a).charge *
        ∑ σ, ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x) ∧
    vneOfKernel nuclei (spinSummedKernel γ) ≤ 0 ∧
    (∀ (γ' : Γ → Kernel),
        (∀ σ x, (γ' σ x x).re = (γ σ x x).re) →
          vneOfKernel nuclei (spinSummedKernel γ') =
            vneOfKernel nuclei (spinSummedKernel γ)) := by
  refine ⟨vne_spin nuclei γ hI, vne_spin_nonpos nuclei γ hZ hρ hI, ?_⟩
  intro γ' h
  exact vne_eq_of_same_diagonal nuclei γ γ' h

/-- Single-determinant corollary: the energy is the negative sum over nuclei
and occupied spin orbitals of the one-electron Coulomb integrals. -/
theorem slater_main
    {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus) {n : ℕ}
    (D : SlaterOrbitals n)
    (hI : ∀ a i, Integrable
      (fun x : Space => ‖D.orbital i x‖ ^ 2 *
        coulombKernel (nuclei a).position x) volume) :
    vneOfKernel nuclei (SlaterOrbitals.kernel D) =
      -∑ a, (nuclei a).charge *
        ∑ i : Fin n, ∫ x, ‖D.orbital i x‖ ^ 2 *
          coulombKernel (nuclei a).position x := by
  rw [vneOfSlater_eq_vneDensity]
  exact slater_vne_eq_orbital_sum nuclei D hI

/-- Non-vacuity: the hypotheses of `vne_main` are satisfiable.  A single
nucleus of charge one and a spin-resolved kernel with zero diagonal are
admissible; the corresponding attraction energy is zero. -/
theorem witness_main_hypotheses :
    ∃ (nuclei : Unit → Nucleus) (γ : Unit → Kernel),
      (∀ a, 0 ≤ (nuclei a).charge) ∧
      (∀ σ x, 0 ≤ (γ σ x x).re) ∧
      (∀ a σ, Integrable
        (fun x : Space => (γ σ x x).re * coulombKernel (nuclei a).position x)
        volume) := by
  refine ⟨fun _ => ⟨0, 1⟩, fun _ _ _ => 0, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro σ x
    simp
  · intro a σ
    simp

/-- The zero-density model has zero electron-nuclear attraction energy. -/
theorem vne_zero
    {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus) :
    vne nuclei (fun _ : Space => 0) = 0 := by
  simp [vne]

end VNE
