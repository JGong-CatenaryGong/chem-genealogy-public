/-
  Relation bridge layer: TH-000087 (Franck–Condon Factors and Huang–Rhys
  Poisson Distribution, v3) and TH-000241 (Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State, v1).

  The bridge is a formal environment construction: the left-hand centered
  Poisson weights `P_v = FCPOIS.fcIntensity S v` are pushed forward to the
  right-hand active coordinate `Q = L (v - S)` with a reference length `L > 0`.
  The resulting environment has mean `0` and variance `L² S`.  This is an
  explicit modeling convention, not a physical identification of a vibrational
  quantum number with a nuclear coordinate.

  关系桥接层：TH-000087 与 TH-000241。桥是形式环境构造，不是物理识别。
-/

import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace ChemRelation

open MeasureTheory
open scoped BigOperators

noncomputable section

def centeredPoissonMeasure (S L : ℝ) : Measure ℝ :=
  Measure.sum (fun v : ℕ =>
    ENNReal.ofReal (FCPOIS.fcIntensity S v) • Measure.dirac (L * ((v : ℝ) - S)))

/-- Bridge convention: an environment is the centered Poisson image of the
    left-hand Franck–Condon weights with reference length `L`. -/
def PoissonEnvironmentBridge (S L : ℝ) (Γ : HTVIB.Environment) : Prop :=
  Γ.μ = centeredPoissonMeasure S L

/-- The variance scale of the bridge: `σ² = L² S`. -/
def mappedVariance (S L : ℝ) : ℝ := L ^ 2 * S

end

end ChemRelation
