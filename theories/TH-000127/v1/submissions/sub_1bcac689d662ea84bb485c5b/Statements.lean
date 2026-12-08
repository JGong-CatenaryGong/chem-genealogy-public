import Proofs.Conservation
import Proofs.Orthant
import Proofs.Loss

namespace CRN

theorem network_invariants {I R : Type*} [Fintype I] [Fintype R]
    (N : I → R → ℤ) (v : (I → ℝ) → R → ℝ) (y : I → ℝ) (reactant : I → R → Prop)
    (c : ℝ → I → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hy : ∀ j, ∑ i, y i * (N i j : ℝ) = 0)
    (consumed : ∀ i j, N i j < 0 → reactant i j)
    (rate_pos : ∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ v x j)
    (vanish : ∀ x, (∀ i, 0 ≤ x i) → ∀ i j, reactant i j → x i = 0 → v x j = 0)
    (hv : LocallyLipschitz v)
    (ode : ∀ t ∈ Set.Icc 0 T, ∀ i, HasDerivWithinAt (fun u => c u i)
      (field N v (c t) i) (Set.Icc 0 T) t) (initial : ∀ i, 0 ≤ c 0 i) :
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun u => pool y (c u)) 0 (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, pool y (c t) = pool y (c 0)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ c t i) ∧
    (∀ i (L : ℝ), 0 < c 0 i →
      (∀ s ∈ Set.Icc 0 T, -(L * c s i) ≤ field N v (c s) i) →
      ∀ t ∈ Set.Icc 0 T, c 0 i * Real.exp (-(L*t)) ≤ c t i ∧ 0 < c t i) := by
  obtain ⟨hd, hc⟩ := conservation N v y c _ (convex_Icc _ _) ⟨le_rfl, hT⟩ hy ode
  have hb := boundary N v reactant consumed rate_pos vanish
  refine ⟨hd, hc, ?_, ?_⟩
  · exact orthant_invariant (field N v) c T hT (field_locally_lipschitz N v hv) hb ode initial
  · intro i L hinit loss t ht
    have sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
    exact loss_bound (fun s => c s i) (fun s => field N v (c s) i) t L ht.1 hinit
      (fun s hs => (ode s (sub hs) i).mono sub) (fun s hs => loss s (sub hs))

end CRN
