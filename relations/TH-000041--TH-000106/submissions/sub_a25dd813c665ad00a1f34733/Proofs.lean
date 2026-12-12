/-
派生结果 / Derived corollaries.
-/
import Statements

namespace ChemRelation

open ChemLean.Kernel RehmWeller MLJ

/-- **单抛物线退化**：若每条通道都满足能隙对齐，则 MLJ 的总速率因子化为
黄金律前因子 × Franck–Condon 权重系综平均 × 以 Rehm–Weller 自由能为
驱动力的 Marcus 活化因子。这正是"振动电子求和退化为单抛物线经典 Marcus
速率"的形式化表述。

When every channel satisfies the gap alignment, the MLJ total rate
factorises into the golden-rule prefactor, the ensemble-averaged
Franck–Condon weight, and the Marcus activation factor driven by the
Rehm–Weller free energy. -/
theorem marcusReduction {I J H : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e eps0 epsS ox red x a ε Λ Δ ℏ β : ℝ}
    (_he : 0 < e) (_h0 : 0 < eps0) (_hs : 0 < epsS) (_ha : 0 < a)
    (hβ : 0 < β) (_hΛ : 0 < Λ) (_hℏ : 0 < ℏ)
    (hx : excitationAlignment x ε)
    (e₀ : I → ℝ) (e₁ : J → ℝ) (u : I → H) (v : J → H)
    (hg : ∀ i j, gapAlignment e eps0 epsS ox red a (e₀ i) (e₁ j)) :
    MLJ.totalRate (MLJ.reactant β hβ e₀) Λ Δ ℏ ε e₁ u v =
      MLJ.prefactor β Λ Δ ℏ *
        (MLJ.reactant β hβ e₀).ensembleAverage (fun i => ∑ j, MLJ.overlapSq (u i) (v j)) *
        activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val := by
  have hprof : ∀ i j, MLJ.profile β Λ ε (e₀ i) (e₁ j) =
      activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val :=
    fun i j => profileComposition hx (hg i j)
  have hsum : ∀ i, ∑ j, MLJ.overlapSq (u i) (v j) * MLJ.profile β Λ ε (e₀ i) (e₁ j) =
      activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val *
        ∑ j, MLJ.overlapSq (u i) (v j) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hprof i j]
    ring
  change MLJ.prefactor β Λ Δ ℏ *
      (MLJ.reactant β hβ e₀).ensembleAverage (fun i =>
        ∑ j, MLJ.overlapSq (u i) (v j) * MLJ.profile β Λ ε (e₀ i) (e₁ j)) = _
  simp only [DiscreteEnsemble.ensembleAverage]
  simp_rw [hsum]
  have key : ∑ i, (MLJ.reactant β hβ e₀).prob i *
      (activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val *
        ∑ j, MLJ.overlapSq (u i) (v j)) =
      activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val *
        ∑ i, (MLJ.reactant β hβ e₀).prob i * ∑ j, MLJ.overlapSq (u i) (v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [key]
  ring

end ChemRelation
