/-
  Proofs for the formal coincidence between TH-000025 (Einstein detailed
  balance) and TH-000087 (Franck–Condon / Huang–Rhys Poisson distribution).

  The key observation is that the right-hand shift identity
    `(v + 1) * P_{v+1} = S * P_v`
  (`FCPOIS.fcIntensity_succ_mul`) has exactly the product form of the left-hand
  degeneracy-weighted detailed-balance identity
    `g1 * B12 = g2 * B21`
  after the formal substitution `g1 = v + 1`, `g2 = S`, `B12 = P_{v+1}`,
  `B21 = P_v`.  Composing this with the left-hand biconditional
  `Einstein.absorptionCoefficient_eq_iff` also gives `(g2/g1) * B21 = B12`.

  证明：右侧 Poisson 位移恒等式 `(v+1)P_{v+1} = S P_v` 在形式代换
  `g1=v+1, g2=S, B12=P_{v+1}, B21=P_v` 下正是左侧细平衡恒等式，配合左侧双条件句
  即得吸收系数等于 `B12`。这只是代数巧合，不是物理模型识别。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ChemRelation

noncomputable section

/-- **Algebraic coincidence (core).**  For every real `S` and every
    `v : ℕ`, the right-hand Poisson shift identity
    `(v+1) P_{v+1} = S P_v` is an instance of the left-hand Einstein
    detailed-balance predicate under the formal mapping B1. -/
theorem poisson_detailedBalance (S : ℝ) (v : ℕ) :
    Einstein.detailedBalance (mappedG1 v) (mappedG2 S)
      (mappedB12 S v) (mappedB21 S v) := by
  unfold Einstein.detailedBalance mappedG1 mappedG2 mappedB12 mappedB21
  simpa using FCPOIS.fcIntensity_succ_mul S v

/-- Under the same formal mapping B1, the card's absorption coefficient
    `(g2 / g1) * B21` equals `B12 = P_{v+1}`.  This composes the right-hand
    Poisson recurrence with the left-hand biconditional
    `Einstein.absorptionCoefficient_eq_iff`. -/
theorem poisson_absorptionCoefficient_eq (S : ℝ) (v : ℕ) :
    Einstein.absorptionCoefficient (mappedG1 v) (mappedG2 S) (mappedB21 S v)
      = mappedB12 S v := by
  have hg1 : mappedG1 v ≠ 0 := by
    unfold mappedG1
    positivity
  exact (Einstein.absorptionCoefficient_eq_iff (g1 := mappedG1 v)
    (g2 := mappedG2 S) (B12 := mappedB12 S v) (B21 := mappedB21 S v)
    hg1).mpr (poisson_detailedBalance S v)

/-- The bundled left-hand interface instantiated by the mapping B1 satisfies
    left-hand detailed balance (for `0 < S`). -/
theorem mappedTwoLevel_isDetailedBalanced (S : ℝ) (v : ℕ) (hS : 0 < S) :
    (mappedTwoLevel S v hS).isDetailedBalanced := by
  unfold Einstein.TwoLevelEinstein.isDetailedBalanced mappedTwoLevel
  exact poisson_detailedBalance S v

/-- The bundled left-hand interface instantiated by the mapping B1 has its
    card absorption coefficient equal to its `B12` (for `0 < S`). -/
theorem mappedTwoLevel_absorptionCoefficient_eq (S : ℝ) (v : ℕ) (hS : 0 < S) :
    (mappedTwoLevel S v hS).absorptionCoefficient = (mappedTwoLevel S v hS).B12 := by
  unfold Einstein.TwoLevelEinstein.absorptionCoefficient mappedTwoLevel
  exact poisson_absorptionCoefficient_eq S v

/-- Left-hand bundled biconditional instantiated on the mapped Poisson data. -/
theorem mappedTwoLevel_iff (S : ℝ) (v : ℕ) (hS : 0 < S) :
    (mappedTwoLevel S v hS).absorptionCoefficient = (mappedTwoLevel S v hS).B12 ↔
      (mappedTwoLevel S v hS).isDetailedBalanced :=
  Einstein.TwoLevelEinstein.absorptionCoefficient_eq_iff (mappedTwoLevel S v hS)

/-- Right-hand `S = λ/(ħω) = m ω (Δq)²/(2ħ)` is strictly positive whenever the
    right-hand displaced equal-frequency model has a nonzero displacement. -/
theorem model_S_pos (M : FCPOIS.DisplacedEqualFrequencyModel) (hΔq : M.Δq ≠ 0) :
    0 < M.S := by
  unfold FCPOIS.DisplacedEqualFrequencyModel.S
  have hq : 0 < M.Δq ^ 2 := by
    rcases lt_or_gt_of_ne hΔq with hneg | hpos
    · have hpos' : 0 < -M.Δq := by linarith
      have hsq : M.Δq ^ 2 = (-M.Δq) ^ 2 := by ring
      rw [hsq]
      positivity
    · positivity
  exact div_pos (mul_pos (mul_pos M.mass_pos M.omega_pos) hq)
    (mul_pos (by norm_num) M.hbar_pos)

/-! ## Concrete nonempty witness -/

/-- Concrete bundled left-hand witness obtained from the right-hand Poisson
    data `S = 2`, `v = 1`: `(g1, g2, B12, B21) = (2, 2, P_2, P_1)` with
    `P_1 = P_2 = 2 e^{-2}`. -/
noncomputable def witnessTwoLevel : Einstein.TwoLevelEinstein :=
  mappedTwoLevel 2 1 (by norm_num)

/-- Concrete values of the nonempty witness: both degeneracy slots are `2`,
    both B slots equal `2 e^{-2}`, the card absorption coefficient equals
    `2 e^{-2}`, and detailed balance holds. -/
theorem witness_values :
    witnessTwoLevel.g1 = 2 ∧
    witnessTwoLevel.g2 = 2 ∧
    witnessTwoLevel.B12 = 2 * Real.exp (-2) ∧
    witnessTwoLevel.B21 = 2 * Real.exp (-2) ∧
    witnessTwoLevel.absorptionCoefficient = 2 * Real.exp (-2) ∧
    witnessTwoLevel.isDetailedBalanced := by
  have hvals := FCPOIS.nt_values_at_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessTwoLevel, mappedTwoLevel, mappedG1]
  · norm_num [witnessTwoLevel, mappedTwoLevel, mappedG2]
  · show FCPOIS.fcIntensity 2 (1 + 1) = 2 * Real.exp (-2)
    simpa using hvals.2.2
  · show FCPOIS.fcIntensity 2 1 = 2 * Real.exp (-2)
    exact hvals.2.1
  · have h := mappedTwoLevel_absorptionCoefficient_eq 2 1 (by norm_num)
    have hB : witnessTwoLevel.B12 = 2 * Real.exp (-2) := by
      show FCPOIS.fcIntensity 2 (1 + 1) = 2 * Real.exp (-2)
      simpa using hvals.2.2
    simpa [witnessTwoLevel] using h.trans hB
  · exact mappedTwoLevel_isDetailedBalanced 2 1 (by norm_num)

end

end ChemRelation
