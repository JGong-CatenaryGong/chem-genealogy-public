import Definitions

namespace Clapeyron

open ChemLean.Kernel

noncomputable section

/-- The two-point logarithmic relation stated on the Theory Card.
理论卡所述的两点对数关系。 -/
abbrev IntegratedVaporPressureRelation (C : PhysicalConstants) (pressure : ℝ → ℝ)
    (H T₁ T₂ : ℝ) : Prop :=
  Real.log (pressure T₂ / pressure T₁) =
    -H / C.R * (1 / T₂ - 1 / T₁)

end

end Clapeyron
