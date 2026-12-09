/-
  Verbatim copy of the TH-000060 (eightfold two-electron-integral symmetry) interface
  definitions / TH-000060（双电子积分八重对称性）接口定义的逐字副本。
-/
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

def Eightfold {ι : Type*} (v : Quartet ι → ℝ) (a b : ι × ι) : Prop :=
  v (a,b) = v (a.swap,b) ∧ v (a,b) = v (a,b.swap) ∧
  v (a,b) = v (a.swap,b.swap) ∧ v (a,b) = v (b,a) ∧
  v (a,b) = v (b.swap,a) ∧ v (a,b) = v (b,a.swap) ∧
  v (a,b) = v (b.swap,a.swap)

end ERISYM
