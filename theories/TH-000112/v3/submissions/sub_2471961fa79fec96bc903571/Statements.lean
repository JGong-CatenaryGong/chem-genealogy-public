import Definitions

namespace Clausius
open ChemLean.Kernel MeasureTheory

theorem entropy_balance_consequences {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : X → ℝ) (T : X → Set.Ioi (0 : ℝ)) (A B : ThermoState)
    (_hInt : Integrable (fun x => q x / (T x : ℝ)) m)
    (g : ℝ) (reversible : Prop)
    (balance : deltaS A B = entropyFlow m q T + g) (nonneg : 0 ≤ g)
    (rev_zero : reversible → g = 0) :
    let F := entropyFlow m q T
    let G := production A B F
    G = g ∧ 0 ≤ G ∧ F ≤ deltaS A B ∧
    (F < deltaS A B ↔ 0 < G) ∧
    (A = B → F ≤ 0) ∧ (A = B → reversible → F = 0) ∧
    ((∀ x, q x = 0) → deltaS A B = G ∧ 0 ≤ deltaS A B) ∧
    ((∀ x, q x = 0) → reversible → deltaS A B = 0 ∧ G = 0) := by
  dsimp only
  have prod_eq : production A B (entropyFlow m q T) = g := by
    unfold production
    rw [balance]
    exact add_sub_cancel_left _ _
  rw [prod_eq]
  refine ⟨rfl, nonneg, by linarith, by constructor <;> intro h <;> linarith, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    simp [deltaS] at balance
    linarith
  · rintro rfl hr
    simp [deltaS, rev_zero hr] at balance
    linarith
  · intro hq
    rw [entropyFlow_zero m q T hq, zero_add] at balance
    exact ⟨balance, balance.symm ▸ nonneg⟩
  · intro hq hr
    rw [entropyFlow_zero m q T hq, zero_add] at balance
    exact ⟨balance.trans (rev_zero hr), rev_zero hr⟩

end Clausius
