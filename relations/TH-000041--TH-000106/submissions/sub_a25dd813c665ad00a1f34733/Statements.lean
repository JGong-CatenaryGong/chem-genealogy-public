/-
主声明 / Main declarations of the relation.

`ChemRelation.Result` is the primary declaration: under the two bridge premises
(excitation alignment and channel-gap alignment) the MLJ channel weight is the
golden-rule prefactor times the Boltzmann population times the Franck–Condon
factor times the classical Marcus activation factor built on the Rehm–Weller
driving force.
-/
import Definitions

namespace ChemRelation

open RehmWeller MLJ

/-- 桥前提的推论：通道能隙减去激发能恰等于 Rehm–Weller 自由能。 -/
theorem alignedGap {e eps0 epsS ox red x a ε e₀ᵢ e₁ⱼ : ℝ}
    (hx : excitationAlignment x ε) (hg : gapAlignment e eps0 epsS ox red a e₀ᵢ e₁ⱼ) :
    e₁ⱼ - e₀ᵢ - ε = (RehmWeller.freeEnergy e eps0 epsS ox red x a).val := by
  rw [RehmWeller.equation, hg, ← hx]
  ring

/-- 核心合成恒等式：MLJ 轮廓等于以 Rehm–Weller 驱动力为自变量的 Marcus 活化因子。 -/
theorem profileComposition {e eps0 epsS ox red x a ε Λ β e₀ᵢ e₁ⱼ : ℝ}
    (hx : excitationAlignment x ε) (hg : gapAlignment e eps0 epsS ox red a e₀ᵢ e₁ⱼ) :
    MLJ.profile β Λ ε e₀ᵢ e₁ⱼ =
      activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val := by
  have h := alignedGap hx hg
  simp only [MLJ.profile, activationFactor]
  rw [show Λ - ε + e₁ⱼ - e₀ᵢ = Λ + (e₁ⱼ - e₀ᵢ - ε) by ring, h]

/-- **主结果（条件组合）**：在两条桥前提下，MLJ 的单通道权重恰好是
黄金律前因子 × Boltzmann 布居 × Franck–Condon 因子 × 以 Rehm–Weller
自由能为驱动力的 Marcus 活化因子。

Under the bridge premises, the Rehm–Weller free energy is exactly the
`ΔG` argument of the Marcus activation factor that multiplies the MLJ
channel weight. -/
theorem Result {I J H : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e eps0 epsS ox red x a ε Λ Δ ℏ β : ℝ}
    (_he : 0 < e) (_h0 : 0 < eps0) (_hs : 0 < epsS) (_ha : 0 < a)
    (hβ : 0 < β) (_hΛ : 0 < Λ) (_hℏ : 0 < ℏ)
    (hx : excitationAlignment x ε)
    (e₀ : I → ℝ) (e₁ : J → ℝ) (u : I → H) (v : J → H) (i : I) (j : J)
    (hg : gapAlignment e eps0 epsS ox red a (e₀ i) (e₁ j)) :
    MLJ.channel (MLJ.reactant β hβ e₀) Λ Δ ℏ ε e₁ u v i j =
      MLJ.prefactor β Λ Δ ℏ * (MLJ.reactant β hβ e₀).prob i *
        MLJ.overlapSq (u i) (v j) *
        activationFactor β Λ (RehmWeller.freeEnergy e eps0 epsS ox red x a).val := by
  have h := profileComposition (e := e) (eps0 := eps0) (epsS := epsS) (ox := ox)
    (red := red) (x := x) (a := a) (ε := ε) (Λ := Λ) (β := β) (e₀ᵢ := e₀ i) (e₁ⱼ := e₁ j) hx hg
  change MLJ.prefactor β Λ Δ ℏ * (MLJ.reactant β hβ e₀).prob i *
      MLJ.overlapSq (u i) (v j) * MLJ.profile β Λ ε (e₀ i) (e₁ j) = _
  rw [h]

/-- **相容性边界 / 排除点（可区分性）**：把激发能提高 `2Λ` 使 Rehm–Weller
自由能严格更负（由 `RehmWeller.drivingForce` 直接给出），却让 MLJ 的
振动电子轮廓保持完全不变。因此 Rehm–Weller 关于驱动力的严格单调性
不能传递为 MLJ 速率的单调性：在 `|ΔG| ≥ Λ` 的倒转区两者可被区分。

Raising the excitation energy by `2Λ` makes the Rehm–Weller free energy
strictly more negative, yet leaves the MLJ vibronic profile exactly
unchanged. The strict monotonicity of the driving force is therefore not
inherited by the rate. -/
theorem invertedRegime {e eps0 epsS ox red a Λ β : ℝ}
    (he : 0 < e) (h0 : 0 < eps0) (hs : 0 < epsS) (ha : 0 < a)
    (hΛ : 0 < Λ) (e₀ᵢ e₁ⱼ : ℝ) :
    (RehmWeller.freeEnergy e eps0 epsS ox red (e₁ⱼ - e₀ᵢ + 2 * Λ) a).val <
      (RehmWeller.freeEnergy e eps0 epsS ox red (e₁ⱼ - e₀ᵢ) a).val
    ∧ MLJ.profile β Λ (e₁ⱼ - e₀ᵢ + 2 * Λ) e₀ᵢ e₁ⱼ =
        MLJ.profile β Λ (e₁ⱼ - e₀ᵢ) e₀ᵢ e₁ⱼ := by
  obtain ⟨_, hmono, _⟩ := RehmWeller.drivingForce he h0 hs ox red (e₁ⱼ - e₀ᵢ) a ha
  refine ⟨hmono _ (by linarith), ?_⟩
  simp only [MLJ.profile]
  apply congrArg Real.exp
  ring

/-- **非空具体见证**：所有前提在具体数值上可同时满足，主声明不是空前提的
平凡推论。取 `e = ε₀ = εₛ = a = 1`、`ox = 1/(4π)`、`red = 0`，则
Rehm–Weller 自由能在 `x = 0` 时为 `0`，在 `x = 2` 时为 `-2`；而
`Λ = 1` 时两个 MLJ 轮廓都等于 `exp(-1/4)`。

A concrete non-vacuous instance: every hypothesis is satisfied by explicit
numbers, and the two excitation energies `0` and `2` give the same MLJ
profile `exp(-1/4)` although the Rehm–Weller free energy drops from `0`
to `-2`. -/
theorem witness :
    (RehmWeller.freeEnergy 1 1 1 (1 / (4 * Real.pi)) 0 0 1).val = 0 ∧
    (RehmWeller.freeEnergy 1 1 1 (1 / (4 * Real.pi)) 0 2 1).val = -2 ∧
    MLJ.profile 1 1 0 0 0 = Real.exp (-(1 : ℝ) / 4) ∧
    MLJ.profile 1 1 2 0 0 = Real.exp (-(1 : ℝ) / 4) ∧
    excitationAlignment 0 0 ∧
    gapAlignment 1 1 1 (1 / (4 * Real.pi)) 0 1 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [RehmWeller.equation]; ring
  · rw [RehmWeller.equation]; ring
  · norm_num [MLJ.profile]
  · norm_num [MLJ.profile]
  · unfold gapAlignment; ring

end ChemRelation
