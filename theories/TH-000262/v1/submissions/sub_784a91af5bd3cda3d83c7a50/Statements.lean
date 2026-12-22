import Proofs

/-!
# Statements for the electron-electron repulsion energy (TH-000262)

The primary result `VEE.vee_main` bundles:

1. the spin-summed formula with the card's factor `1/2`;
2. nonnegativity for nonnegative spin-resolved pair densities;
3. the Coulomb / exchange-correlation split in which the Coulomb part depends
   only on the 1-RDM diagonal;
4. dependence of the energy only on the pair density diagonal of the 2-RDM.

The witness `VEE.witness_main_hypotheses` shows that the hypotheses are
satisfiable.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace VEE

/-- Primary theorem: the exact electron-electron repulsion energy from the
spin-summed second-order reduced density matrix. -/
theorem vee_main
    {Γ : Type*} [Fintype Γ] (γ1 : Kernel) (γ2 : Γ → PairKernel)
    (hρ : ∀ (σ : Γ) (x y : Space), 0 ≤ (γ2 σ x y x y).re)
    (hI : ∀ σ, Integrable (pairInteraction (γ2 σ)) (volume.prod volume)) :
    (electronRepulsionEnergy (spinSummedPairKernel γ2) =
      (1 / 2 : ℝ) *
        ∑ σ : Γ, ∫ z, pairInteraction (γ2 σ) z ∂(volume.prod volume)) ∧
    (0 ≤ electronRepulsionEnergy (spinSummedPairKernel γ2)) ∧
    (electronRepulsionEnergy (spinSummedPairKernel γ2) =
      coulombPart γ1 +
        exchangeCorrelationPart γ1 (spinSummedPairKernel γ2)) ∧
    (∀ γ2' : Γ → PairKernel,
      (∀ (σ : Γ) (x y : Space), (γ2' σ x y x y).re = (γ2 σ x y x y).re) →
      electronRepulsionEnergy (spinSummedPairKernel γ2') =
        electronRepulsionEnergy (spinSummedPairKernel γ2)) := by
  refine ⟨vee_spin γ2 hI, vee_spin_nonneg γ2 hρ,
    vee_eq_coulomb_add_exchange γ1 (spinSummedPairKernel γ2), ?_⟩
  intro γ2' h
  apply vee_eq_of_same_pairdensity
  intro x y
  unfold spinSummedPairKernel
  rw [Complex.re_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun σ _ => h σ x y

/-- Non-vacuity: the hypotheses of `vee_main` are satisfiable.  The zero pair
kernel on a one-point spin index is admissible and has zero repulsion energy. -/
theorem witness_main_hypotheses :
    ∃ (γ2 : Unit → PairKernel),
      (∀ (σ : Unit) (x y : Space), 0 ≤ (γ2 σ x y x y).re) ∧
      (∀ σ, Integrable (pairInteraction (γ2 σ)) (volume.prod volume)) ∧
      electronRepulsionEnergy (spinSummedPairKernel γ2) = 0 := by
  refine ⟨fun _ _ _ _ _ => (0 : ℂ), ?_, ?_, ?_⟩
  · intro σ x y
    simp
  · intro σ
    have hfun : pairInteraction (fun _ _ _ _ => (0 : ℂ)) =
        fun _ : Space × Space => (0 : ℝ) := by
      funext z
      simp [pairInteraction]
    rw [hfun]
    exact integrable_zero (α := Space × Space) (ε' := ℝ) (volume.prod volume)
  · unfold electronRepulsionEnergy spinSummedPairKernel pairInteraction
    simp

end VEE
