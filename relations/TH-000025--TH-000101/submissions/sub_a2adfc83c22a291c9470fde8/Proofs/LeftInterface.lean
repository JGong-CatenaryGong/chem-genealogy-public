/-
  Verbatim copy of the TH-000025 (Einstein A/B detailed balance) interface definitions
  used by this relation / TH-000025（Einstein 系数细平衡）接口定义的逐字副本。

  Only the declarations referenced by the bridge are copied; the card's main theorem
  `Einstein.absorptionCoefficient_eq_iff` is restated in `Statements.lean` from these
  definitions (the copy keeps the exact definitional bodies, so the restatement is
  definitionally the card's statement).
-/
import Mathlib.Data.Real.Basic

namespace Einstein

/-- Degeneracy-weighted Einstein detailed balance between two levels:
    `g1 * B12 = g2 * B21`. -/
def detailedBalance (g1 g2 B12 B21 : ℝ) : Prop :=
  g1 * B12 = g2 * B21

/-- The absorption coefficient as the theory card defines it: `(g2 / g1) * B21`. -/
noncomputable def absorptionCoefficient (g1 g2 B21 : ℝ) : ℝ :=
  (g2 / g1) * B21

/-- Bundled two-level Einstein data with positive degeneracies. -/
structure TwoLevelEinstein where
  g1 : ℝ
  g2 : ℝ
  B12 : ℝ
  B21 : ℝ
  g1_pos : 0 < g1
  g2_pos : 0 < g2

namespace TwoLevelEinstein

/-- The card's absorption coefficient of a bundled two-level system. -/
noncomputable def absorptionCoefficient (E : TwoLevelEinstein) : ℝ :=
  Einstein.absorptionCoefficient E.g1 E.g2 E.B21

/-- The detailed-balance predicate of a bundled two-level system. -/
def isDetailedBalanced (E : TwoLevelEinstein) : Prop :=
  Einstein.detailedBalance E.g1 E.g2 E.B12 E.B21

theorem g1_ne_zero (E : TwoLevelEinstein) : E.g1 ≠ 0 :=
  ne_of_gt E.g1_pos

end TwoLevelEinstein

end Einstein
