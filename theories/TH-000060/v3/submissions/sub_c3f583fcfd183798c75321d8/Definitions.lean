import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Card
import ChemLean.Kernel.Symmetry

namespace ERISYM

open MeasureTheory

abbrev Quartet (ι : Type*) := (ι × ι) × (ι × ι)

noncomputable def integrand {ι X : Type*} [PseudoMetricSpace X] (χ : ι → X → ℝ)
    (q : Quartet ι) (x y : X) : ℝ :=
  (χ q.1.1 x * χ q.1.2 x) * (dist x y)⁻¹ * (χ q.2.1 y * χ q.2.2 y)

noncomputable def eri {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) (q : Quartet ι) : ℝ :=
  ∫ x, ∫ y, integrand χ q x y ∂μ ∂μ

def variants {ι : Type*} (q : Quartet ι) : List (Quartet ι) :=
  let (a, b) := q
  [(a,b), (a.swap,b), (a,b.swap), (a.swap,b.swap),
   (b,a), (b.swap,a), (b,a.swap), (b.swap,a.swap)]

end ERISYM
