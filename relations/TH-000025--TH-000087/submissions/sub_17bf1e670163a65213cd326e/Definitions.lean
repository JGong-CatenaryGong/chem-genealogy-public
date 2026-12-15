/-
  Relation bridge layer: TH-000025 (Einstein A/B Coefficient Detailed-Balance
  Relation, v3) and TH-000087 (Franck–Condon Factors and Huang–Rhys Poisson
  Distribution, v3).

  The left interface provides the algebraic detailed-balance predicate
  `Einstein.detailedBalance g1 g2 B12 B21 : g1 * B12 = g2 * B21`, the card's
  absorption coefficient `Einstein.absorptionCoefficient g1 g2 B21 = (g2/g1)*B21`,
  and the biconditional `Einstein.absorptionCoefficient_eq_iff`.

  The right interface provides the Poisson Franck–Condon weights
  `FCPOIS.fcIntensity S v = e^{-S} S^v / v!` and the shift identity
  `FCPOIS.fcIntensity_succ_mul S v : (v+1) * P_{v+1} = S * P_v`.

  Bridge convention B1: identify the left-hand detailed-balance parameters with
  the right-hand Poisson recurrence data via
    g1 = v + 1,  g2 = S,  B12 = P_{v+1},  B21 = P_v.
  This is a purely formal algebraic symbol substitution, NOT a physical
  identification of Einstein coefficients with Franck–Condon intensities or of
  degeneracies with quantum numbers.  It is retained as the explicit convention
  predicate `ChemRelation.PoissonBalanceConvention` and the bundled map
  `ChemRelation.mappedTwoLevel` (which needs S > 0 for the positive-degeneracy
  field g2 = S).

  关系桥接层：TH-000025 与 TH-000087。桥 B1 只是把左侧细平衡代数参数形式地
  对应到右侧 Poisson 递推数据，不是 Einstein 系数与 Franck–Condon 强度的物理
  等同；当 S>0 时可构造左侧打包接口 `Einstein.TwoLevelEinstein` 的实例。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- Formal symbol mapping B1 for the lower-level degeneracy slot:
    `g1 = v + 1`, where `v : ℕ` is the final vibrational quantum number. -/
def mappedG1 (v : ℕ) : ℝ := (v : ℝ) + 1

/-- Formal symbol mapping B1 for the upper-level degeneracy slot:
    `g2 = S`, where `S` is the dimensionless Huang–Rhys factor. -/
def mappedG2 (S : ℝ) : ℝ := S

/-- Formal symbol mapping B1 for the absorption-coefficient slot:
    `B12 = P_{v+1} = e^{-S} S^{v+1}/(v+1)!`. -/
noncomputable def mappedB12 (S : ℝ) (v : ℕ) : ℝ :=
  FCPOIS.fcIntensity S (v + 1)

/-- Formal symbol mapping B1 for the stimulated-emission-coefficient slot:
    `B21 = P_v = e^{-S} S^v/v!`. -/
noncomputable def mappedB21 (S : ℝ) (v : ℕ) : ℝ :=
  FCPOIS.fcIntensity S v

/-- Bridge convention B1 as a predicate on left-hand detailed-balance parameters:
    the quadruple `(g1, g2, B12, B21)` is obtained from the right-hand Poisson
    data `(S, v)` by the formal substitution `(v+1, S, P_{v+1}, P_v)`.

    This is a convention / symbol mapping only; no physical identification is
    asserted. -/
def PoissonBalanceConvention (S : ℝ) (v : ℕ) (g1 g2 B12 B21 : ℝ) : Prop :=
  g1 = mappedG1 v ∧ g2 = mappedG2 S ∧
    B12 = mappedB12 S v ∧ B21 = mappedB21 S v

/-- The bundled left-hand two-level interface instantiated by the formal
    mapping B1.  Positivity of `g1 = v + 1` is automatic; positivity of
    `g2 = S` requires the explicit hypothesis `0 < S`. -/
noncomputable def mappedTwoLevel (S : ℝ) (v : ℕ) (hS : 0 < S) :
    Einstein.TwoLevelEinstein where
  g1 := mappedG1 v
  g2 := mappedG2 S
  B12 := mappedB12 S v
  B21 := mappedB21 S v
  g1_pos := by
    unfold mappedG1
    positivity
  g2_pos := by
    unfold mappedG2
    exact hS

end

end ChemRelation
