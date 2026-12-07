import ChemLean.Kernel.Thermo
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Clausius
open ChemLean.Kernel MeasureTheory

noncomputable def entropyFlow {X : Type*} [MeasurableSpace X] (m : Measure X)
    (q : X → ℝ) (T : X → Set.Ioi (0 : ℝ)) : ℝ :=
  ∫ x, q x / (T x : ℝ) ∂m

noncomputable def deltaS (A B : ThermoState) : ℝ := B.S - A.S

noncomputable def production (A B : ThermoState) (flow : ℝ) : ℝ := deltaS A B - flow

theorem entropyFlow_zero {X : Type*} [MeasurableSpace X] (m : Measure X)
    (q : X → ℝ) (T : X → Set.Ioi (0 : ℝ)) (hq : ∀ x, q x = 0) :
    entropyFlow m q T = 0 := by
  simp [entropyFlow, hq]

end Clausius
