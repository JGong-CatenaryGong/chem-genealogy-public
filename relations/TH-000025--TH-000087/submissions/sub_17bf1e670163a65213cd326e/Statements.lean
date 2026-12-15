/-
  Public statements for the formal coincidence between TH-000025 (Einstein A/B
  Coefficient Detailed-Balance Relation, v3) and TH-000087 (Franck–Condon
  Factors and Huang–Rhys Poisson Distribution, v3).

  The main declaration `ChemRelation.Result` records a proved
  `mathematicalCoincidence`: under the formal bridge convention B1
  (`g1=v+1`, `g2=S`, `B12=P_{v+1}`, `B21=P_v`, for `0<S`), the right-hand
  Poisson recurrence `FCPOIS.fcIntensity_succ_mul` makes the left-hand
  `Einstein.detailedBalance` hold and forces the card absorption coefficient to
  equal `B12` through `Einstein.absorptionCoefficient_eq_iff`.

  The concrete witness is `ChemRelation.witnessTwoLevel` at `S=2, v=1`, with
  `g1=g2=2` and `B12=B21=2 e^{-2}` (`ChemRelation.witness_values`).

  Boundary lemmas keep the relation honest: the formal map is not a physical
  identification and is not surjective onto left-hand detailed-balance
  solutions (`ChemRelation.boundary_zero_B_not_in_map`), and the bundled left
  interface requires `S>0` whereas the right model also permits `S=0` at zero
  displacement (`ChemRelation.boundary_S_zero_g2_not_pos`).

  主声明 `ChemRelation.Result` 记录已证明的数学巧合：在形式桥约定 B1 与 `S>0`
  下，右侧 Poisson 位移恒等式使左侧细平衡成立并推出吸收系数等于 `B12`。
  边界引理说明该映射不是物理识别，也不覆盖左侧全部细平衡解。
-/
import Proofs

namespace ChemRelation

noncomputable section

/-- **Main relation declaration.**  Formal algebraic coincidence between the
    right-hand Franck–Condon Poisson recurrence and the left-hand Einstein
    detailed-balance biconditional.

    For every `S : ℝ` with `0 < S` and every `v : ℕ`, the mapped left-hand
    two-level bundle `mappedTwoLevel S v hS` (with `g1=v+1`, `g2=S`,
    `B12=P_{v+1}`, `B21=P_v`) satisfies:
    * left-hand detailed balance `E.isDetailedBalanced`;
    * `E.absorptionCoefficient = E.B12`;
    * the left-hand biconditional `E.absorptionCoefficient = E.B12 ↔
      E.isDetailedBalanced`.

    This is a mathematical coincidence under the formal symbol mapping B1, not
    a model equivalence, result equivalence, or physical identification of
    Einstein coefficients with Franck–Condon intensities. -/
theorem Result (S : ℝ) (v : ℕ) (hS : 0 < S) :
    (mappedTwoLevel S v hS).isDetailedBalanced ∧
      (mappedTwoLevel S v hS).absorptionCoefficient = (mappedTwoLevel S v hS).B12 ∧
      ((mappedTwoLevel S v hS).absorptionCoefficient = (mappedTwoLevel S v hS).B12 ↔
        (mappedTwoLevel S v hS).isDetailedBalanced) :=
  ⟨mappedTwoLevel_isDetailedBalanced S v hS,
   mappedTwoLevel_absorptionCoefficient_eq S v hS,
   mappedTwoLevel_iff S v hS⟩

/-- The same coincidence without bundling, valid for every real `S` (including
    `S = 0`), stated directly on the left-hand algebraic predicates. -/
theorem poisson_identity (S : ℝ) (v : ℕ) :
    Einstein.detailedBalance (mappedG1 v) (mappedG2 S)
        (mappedB12 S v) (mappedB21 S v) ∧
      Einstein.absorptionCoefficient (mappedG1 v) (mappedG2 S) (mappedB21 S v)
        = mappedB12 S v :=
  ⟨poisson_detailedBalance S v, poisson_absorptionCoefficient_eq S v⟩

/-- Main declaration instantiated on the right-hand displaced equal-frequency
    model with nonzero displacement (`M.Δq ≠ 0`), where `M.S > 0`
    (`ChemRelation.model_S_pos`). -/
theorem model_Result (M : FCPOIS.DisplacedEqualFrequencyModel) (hΔq : M.Δq ≠ 0)
    (v : ℕ) :
    (mappedTwoLevel M.S v (model_S_pos M hΔq)).isDetailedBalanced ∧
      (mappedTwoLevel M.S v (model_S_pos M hΔq)).absorptionCoefficient =
        (mappedTwoLevel M.S v (model_S_pos M hΔq)).B12 ∧
      ((mappedTwoLevel M.S v (model_S_pos M hΔq)).absorptionCoefficient =
          (mappedTwoLevel M.S v (model_S_pos M hΔq)).B12 ↔
        (mappedTwoLevel M.S v (model_S_pos M hΔq)).isDetailedBalanced) :=
  Result M.S v (model_S_pos M hΔq)

/-- Nonempty concrete instance of `ChemRelation.Result` at `S = 2`, `v = 1`. -/
theorem witness_Result :
    witnessTwoLevel.isDetailedBalanced ∧
      witnessTwoLevel.absorptionCoefficient = witnessTwoLevel.B12 ∧
      (witnessTwoLevel.absorptionCoefficient = witnessTwoLevel.B12 ↔
        witnessTwoLevel.isDetailedBalanced) := by
  simpa [witnessTwoLevel] using Result 2 1 (by norm_num)

/-- **Exclusion / distinguishability boundary.**  The formal mapping B1 does
    not cover all left-hand detailed-balance solutions: `(g1,g2,B12,B21) =
    (1,1,0,0)` satisfies left-hand detailed balance, but cannot arise from any
    pair `(S,v)` under B1 because `g1=1` forces `v=0`, `g2=1` forces `S=1`,
    and then `P_0 = e^{-1} > 0` contradicts `B21 = 0`.

    Thus the relation is a formal coincidence/embedding, not a result
    equivalence or surjectivity statement. -/
theorem boundary_zero_B_not_in_map :
    Einstein.detailedBalance 1 1 0 0 ∧
      ¬ ∃ (S : ℝ) (v : ℕ), PoissonBalanceConvention S v 1 1 0 0 := by
  constructor
  · unfold Einstein.detailedBalance
    norm_num
  · rintro ⟨S, v, hconv⟩
    unfold PoissonBalanceConvention at hconv
    rcases hconv with ⟨hg1, hg2, _hB12, hB21⟩
    have hv : v = 0 := by
      unfold mappedG1 at hg1
      have hveq : (v : ℝ) = 0 := by linarith
      exact_mod_cast hveq
    have hS : S = 1 := by
      unfold mappedG2 at hg2
      exact hg2.symm
    subst hv
    subst hS
    have hpos : 0 < FCPOIS.fcIntensity 1 0 :=
      FCPOIS.fcIntensity_pos 1 (by norm_num) 0
    unfold mappedB21 at hB21
    linarith

/-- **Positivity boundary.**  Under the bundled mapping `g2 = S`, the right
    model allows zero displacement `Δq = 0` giving `S = 0`
    (`FCPOIS.nt_delta_at_zero`); then `g2 = 0` is not a positive degeneracy, so
    the bundled left interface `Einstein.TwoLevelEinstein` cannot be formed.
    The unbundled algebraic identity `ChemRelation.poisson_identity` still holds
    at `S = 0`. -/
theorem boundary_S_zero_g2_not_pos : ¬ (0 < mappedG2 0) := by
  unfold mappedG2
  norm_num

end

end ChemRelation
