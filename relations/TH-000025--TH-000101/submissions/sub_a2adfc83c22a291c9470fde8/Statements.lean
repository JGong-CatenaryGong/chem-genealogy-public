/-
  Relation TH-000025 ⟷ TH-000101 — bridge definitions and the main relation theorem.
  关系 TH-000025 ⟷ TH-000101 —— 桥接定义与关系主定理。

  【中文】两条卡片都把「两个响应系数」用一个权重绑在一起：Einstein 卡片是
  `B12 = (g₂/g₁)·B21`（代数比值权重，与频率无关），Kramers–Kronig 卡片是
  `χ'(ω) = (2/π)·v`、`χ''(ω) = (−2ω/π)·v`（核权重，`v` 是主值积分泛函）。
  本文件把这一共同骨架抽成 `WeightedIdentity` / `WeightedIdentityC`，证明两张卡片
  都是该骨架的实例，并给出一个可区分性见证：零响应满足两条 KKR 关系，而 Einstein
  细平衡对四元组 (2,1,1,1) 不成立——因此该骨架只是代数层面的巧合，任一卡片的约束
  都不能推出另一张卡片的约束。

  [English] Both cards tie two response coefficients together with a weight: the
  Einstein card is `B12 = (g₂/g₁)·B21` (an algebraic ratio weight, frequency
  independent), the Kramers–Kronig card is `χ'(ω) = (2/π)·v` and
  `χ''(ω) = (−2ω/π)·v` (kernel weights, `v` a principal-value integral functional).
  This file abstracts that common skeleton as `WeightedIdentity` /
  `WeightedIdentityC`, proves both cards are instances of it, and gives a
  distinguishability witness: the zero response satisfies both KK relations while
  Einstein detailed balance fails for (2,1,1,1) — so the skeleton is an algebraic
  coincidence and neither card's constraint implies the other.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChemRelation

/-! ## The shared weighted-identity skeleton / 共享的加权恒等骨架 -/

/-- A weighted identity between two real response coefficients: `x = w * y`.

    两个实响应系数之间的加权恒等：`x = w * y`。 -/
def WeightedIdentity (w x y : ℝ) : Prop := x = w * y

/-- A weighted identity between two complex response coefficients: `x = w * y`.

    两个复响应系数之间的加权恒等：`x = w * y`。 -/
def WeightedIdentityC (w x y : ℂ) : Prop := x = w * y

/-! ## The Einstein card as a weighted identity / Einstein 卡片即加权恒等 -/

/-- The card's absorption coefficient identity `(g₂/g₁)·B21 = B12` is exactly the
weighted identity `WeightedIdentity (g₂/g₁) B12 B21` (the two sides differ only by
the symmetry of equality).

    卡片的吸收系数恒等式 `(g₂/g₁)·B21 = B12` 正是加权恒等
    `WeightedIdentity (g₂/g₁) B12 B21`（两边只差等号的对称性）。 -/
theorem einstein_weighted_schema {g1 g2 B12 B21 : ℝ} :
    Einstein.absorptionCoefficient g1 g2 B21 = B12 ↔
      WeightedIdentity (g2 / g1) B12 B21 := by
  unfold WeightedIdentity Einstein.absorptionCoefficient
  exact eq_comm

/-- With `g₁ ≠ 0`, the weighted identity `B12 = (g₂/g₁)·B21` is the ratio form of
the degeneracy-weighted detailed balance `g₁·B12 = g₂·B21`: cross-multiplying the
weight `g₂/g₁` reproduces exactly the card's biconditional.

    当 `g₁ ≠ 0` 时，加权恒等 `B12 = (g₂/g₁)·B21` 就是带简并度权重的细平衡
    `g₁·B12 = g₂·B21` 的比值形式：把权重 `g₂/g₁` 交叉相乘恰好还原卡片双条件句。 -/
theorem einstein_balance_ratio_schema {g1 g2 B12 B21 : ℝ} (hg1 : g1 ≠ 0) :
    WeightedIdentity (g2 / g1) B12 B21 ↔ Einstein.detailedBalance g1 g2 B12 B21 := by
  unfold WeightedIdentity Einstein.detailedBalance
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith [h]
  · intro h
    field_simp
    nlinarith [h]

/-! ## The Kramers–Kronig card as a weighted identity / Kramers–Kronig 卡片即加权恒等 -/

/-- The even-part Kramers–Kronig relation is the weighted identity
`χ'(ω) = (2/π)·v`, where `v` is the half-line principal value of the even kernel
applied to the absorption part `χ''`.

    偶部 Kramers–Kronig 关系就是加权恒等 `χ'(ω) = (2/π)·v`，其中 `v` 是偶核作用
    在吸收部 `χ''` 上的半线主值。 -/
theorem kkr_even_weighted_schema (χ : KKR.Susceptibility)
    (h : KKR.CardEvenRelation χ) (ω : ℝ) :
    ∃ v : ℂ, KKR.PVEven χ.chi_im ω v ∧
      WeightedIdentityC ((2 : ℂ) / (Real.pi : ℂ)) (χ.chi_re ω : ℂ) v :=
  h ω

/-- The odd-part Kramers–Kronig relation is the weighted identity
`χ''(ω) = (−2ω/π)·v`, with the frequency-dependent kernel weight `−2ω/π`.

    奇部 Kramers–Kronig 关系就是加权恒等 `χ''(ω) = (−2ω/π)·v`，权重 `−2ω/π`
    随频率变化。 -/
theorem kkr_odd_weighted_schema (χ : KKR.Susceptibility)
    (h : KKR.CardOddRelation χ) (ω : ℝ) :
    ∃ v : ℂ, KKR.PVOdd χ.chi_re ω v ∧
      WeightedIdentityC (-(2 * (ω : ℂ) / (Real.pi : ℂ))) (χ.chi_im ω : ℂ) v :=
  h ω

/-! ## Main relation theorem / 关系主定理 -/

/-- **Both cards are instances of the weighted-identity skeleton.**
(i) The Einstein card's coefficient identity is the weighted identity with weight
`g₂/g₁`, and that identity is equivalent to the card's detailed balance once
`g₁ ≠ 0`. (ii)/(iii) The even and odd Kramers–Kronig relations are weighted
identities with weights `2/π` and `−2ω/π`, the principal value `v` playing the role
of the second coefficient.

    **两张卡片都是加权恒等骨架的实例。**（i）Einstein 卡片的系数恒等式是权重
    `g₂/g₁` 的加权恒等，且当 `g₁ ≠ 0` 时该恒等等价于卡片的细平衡；（ii）（iii）
    偶部与奇部 Kramers–Kronig 关系分别是权重 `2/π` 与 `−2ω/π` 的加权恒等，主值
    `v` 充当第二个系数。 -/
theorem weighted_pair_correspondence :
    (∀ g1 g2 B12 B21 : ℝ, g1 ≠ 0 →
      (Einstein.absorptionCoefficient g1 g2 B21 = B12 ↔
        WeightedIdentity (g2 / g1) B12 B21) ∧
      (WeightedIdentity (g2 / g1) B12 B21 ↔
        Einstein.detailedBalance g1 g2 B12 B21)) ∧
    (∀ (χ : KKR.Susceptibility), KKR.CardEvenRelation χ → ∀ ω : ℝ,
      ∃ v : ℂ, KKR.PVEven χ.chi_im ω v ∧
        WeightedIdentityC ((2 : ℂ) / (Real.pi : ℂ)) (χ.chi_re ω : ℂ) v) ∧
    (∀ (χ : KKR.Susceptibility), KKR.CardOddRelation χ → ∀ ω : ℝ,
      ∃ v : ℂ, KKR.PVOdd χ.chi_re ω v ∧
        WeightedIdentityC (-(2 * (ω : ℂ) / (Real.pi : ℂ))) (χ.chi_im ω : ℂ) v) :=
  ⟨fun g1 g2 B12 B21 hg1 =>
      ⟨einstein_weighted_schema, einstein_balance_ratio_schema hg1⟩,
   fun χ h ω => kkr_even_weighted_schema χ h ω,
   fun χ h ω => kkr_odd_weighted_schema χ h ω⟩

/-! ## Distinguishability: the skeleton does not transfer constraints
    可区分性：骨架不传递约束 -/

/-- The identically zero susceptibility. / 恒为零的极化率。 -/
def zeroSusceptibility : KKR.Susceptibility where
  chi := fun _ => 0
  chi_re := fun _ => 0
  chi_im := fun _ => 0
  chi_ofReal := by
    intro ω
    simp

/-- Truncations of the zero absorption part vanish identically.

    零吸收部的截断恒为零。 -/
theorem evenTruncation_zero_fun (ω : ℝ) :
    KKR.evenTruncation (fun _ : ℝ => (0 : ℝ)) ω = fun _ => (0 : ℂ) := by
  funext R
  simp [KKR.evenTruncation, KKR.evenIntegrand]

/-- Truncations of the zero dispersion part vanish identically.

    零色散部的截断恒为零。 -/
theorem oddTruncation_zero_fun (ω : ℝ) :
    KKR.oddTruncation (fun _ : ℝ => (0 : ℝ)) ω = fun _ => (0 : ℂ) := by
  funext R
  simp [KKR.oddTruncation, KKR.oddIntegrand]

theorem zero_response_kkr :
    KKR.CardEvenRelation zeroSusceptibility ∧ KKR.CardOddRelation zeroSusceptibility := by
  constructor
  · intro ω
    refine ⟨0, ?_, by simp [zeroSusceptibility]⟩
    show Tendsto (KKR.evenTruncation (fun _ : ℝ => (0 : ℝ)) ω) atTop (nhds 0)
    rw [evenTruncation_zero_fun ω]
    exact tendsto_const_nhds
  · intro ω
    refine ⟨0, ?_, by simp [zeroSusceptibility]⟩
    show Tendsto (KKR.oddTruncation (fun _ : ℝ => (0 : ℝ)) ω) atTop (nhds 0)
    rw [oddTruncation_zero_fun ω]
    exact tendsto_const_nhds

/-- Einstein detailed balance fails for `g₁ = 2`, `g₂ = 1`, `B12 = 1`, `B21 = 1`.

    Einstein 细平衡对 `g₁ = 2`、`g₂ = 1`、`B12 = 1`、`B21 = 1` 不成立。 -/
theorem einstein_balance_fails : ¬ Einstein.detailedBalance 2 1 1 1 := by
  unfold Einstein.detailedBalance
  norm_num

/-- **Distinguishability.** A susceptibility satisfying both Kramers–Kronig
relations exists (the zero response), while Einstein detailed balance fails on the
quadruple `(2,1,1,1)`: satisfying one card's constraint carries no information
about the other's. Together with `weighted_pair_correspondence` this pins the
relation down as an algebraic coincidence of shape, not an implication.

    **可区分性。** 存在同时满足两条 Kramers–Kronig 关系的极化率（零响应），而
    Einstein 细平衡在四元组 `(2,1,1,1)` 上失败：满足一张卡片的约束对另一张卡片
    的约束不提供任何信息。与 `weighted_pair_correspondence` 合起来，该关系被定位
    为形状上的代数巧合，而非蕴含。 -/
theorem schema_does_not_transfer :
    (KKR.CardEvenRelation zeroSusceptibility ∧ KKR.CardOddRelation zeroSusceptibility) ∧
      ¬ Einstein.detailedBalance 2 1 1 1 :=
  ⟨zero_response_kkr, einstein_balance_fails⟩

/-! ## Relation result / 关系结论 -/

/-- **The relation result.** The two cards share the weighted-identity skeleton, and
that skeleton does not transfer constraints from one card to the other.

    **关系结论。** 两张卡片共享加权恒等骨架，且该骨架不把约束从一张卡片传递到
    另一张。 -/
theorem Result :
    ((∀ g1 g2 B12 B21 : ℝ, g1 ≠ 0 →
      (Einstein.absorptionCoefficient g1 g2 B21 = B12 ↔
        WeightedIdentity (g2 / g1) B12 B21) ∧
      (WeightedIdentity (g2 / g1) B12 B21 ↔
        Einstein.detailedBalance g1 g2 B12 B21)) ∧
    (∀ (χ : KKR.Susceptibility), KKR.CardEvenRelation χ → ∀ ω : ℝ,
      ∃ v : ℂ, KKR.PVEven χ.chi_im ω v ∧
        WeightedIdentityC ((2 : ℂ) / (Real.pi : ℂ)) (χ.chi_re ω : ℂ) v) ∧
    (∀ (χ : KKR.Susceptibility), KKR.CardOddRelation χ → ∀ ω : ℝ,
      ∃ v : ℂ, KKR.PVOdd χ.chi_re ω v ∧
        WeightedIdentityC (-(2 * (ω : ℂ) / (Real.pi : ℂ))) (χ.chi_im ω : ℂ) v)) ∧
    ((KKR.CardEvenRelation zeroSusceptibility ∧ KKR.CardOddRelation zeroSusceptibility) ∧
      ¬ Einstein.detailedBalance 2 1 1 1) :=
  ⟨weighted_pair_correspondence, schema_does_not_transfer⟩

end ChemRelation
