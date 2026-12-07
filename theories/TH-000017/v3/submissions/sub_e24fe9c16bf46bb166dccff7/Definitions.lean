import ChemLean.Kernel.Dimensions

namespace FloryHuggins
open ChemLean.Kernel

noncomputable def f₂ (N φ χ : ℝ) : Quantity Dimension.dimensionless :=
  Quantity.ofReal (1 / (1 - φ) + 1 / (N * φ) - 2 * χ)

noncomputable def f₃ (N φ : ℝ) : Quantity Dimension.dimensionless :=
  Quantity.ofReal (1 / (1 - φ)^2 - 1 / (N * φ^2))

end FloryHuggins
