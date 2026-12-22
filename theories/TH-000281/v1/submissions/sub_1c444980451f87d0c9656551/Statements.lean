import Proofs

/-!
# Card-level statements for TH-000281

本文件给出 Theory Card 层面的标量主定理以及携带局部自由能正则性数据的解包定理。
-/

noncomputable section

namespace CHSPIN

/-- Main result: the stated quartic dispersion has exactly the claimed
instability band, a strictly positive global peak at $k_*^2=-a/(2\kappa)$,
peak value $Ma^2/(4\kappa)$, and a unique positive maximizing wavenumber. -/
theorem spinodalDispersion_main (M κ a : ℝ) (hM : 0 < M) (hκ : 0 < κ) (ha : a < 0) :
    (∀ k, 0 < growthRate M κ a k ↔ 0 < k ^ 2 ∧ k ^ 2 < -a / κ) ∧
      0 < fastestWavenumber κ a ∧
      (fastestWavenumber κ a) ^ 2 = -a / (2 * κ) ∧
      growthRate M κ a (fastestWavenumber κ a) = peakGrowth M κ a ∧
      0 < peakGrowth M κ a ∧
      (∀ k, growthRate M κ a k ≤ peakGrowth M κ a) ∧
      (∀ k, 0 < k → growthRate M κ a k = peakGrowth M κ a →
        k = fastestWavenumber κ a) :=
  dispersion_main_aux M κ a hM hκ ha

/-- Card-data unpacking theorem.  The pointwise twice-differentiability field is
retained in `SpinodalLinearization`; only positivity and negative curvature are
needed for the subsequent algebraic conclusions. -/
theorem spinodalLinearization_main (D : SpinodalLinearization) :
    (∀ k, 0 < growthRate D.mobility D.gradientCoefficient
        (secondDerivative D.freeEnergyDensity D.baseComposition) k ↔
      0 < k ^ 2 ∧ k ^ 2 <
        -secondDerivative D.freeEnergyDensity D.baseComposition / D.gradientCoefficient) ∧
      0 < fastestWavenumber D.gradientCoefficient
        (secondDerivative D.freeEnergyDensity D.baseComposition) ∧
      (fastestWavenumber D.gradientCoefficient
        (secondDerivative D.freeEnergyDensity D.baseComposition)) ^ 2 =
        -secondDerivative D.freeEnergyDensity D.baseComposition /
          (2 * D.gradientCoefficient) ∧
      growthRate D.mobility D.gradientCoefficient
        (secondDerivative D.freeEnergyDensity D.baseComposition)
        (fastestWavenumber D.gradientCoefficient
          (secondDerivative D.freeEnergyDensity D.baseComposition)) =
        peakGrowth D.mobility D.gradientCoefficient
          (secondDerivative D.freeEnergyDensity D.baseComposition) ∧
      0 < peakGrowth D.mobility D.gradientCoefficient
        (secondDerivative D.freeEnergyDensity D.baseComposition) ∧
      (∀ k, growthRate D.mobility D.gradientCoefficient
        (secondDerivative D.freeEnergyDensity D.baseComposition) k ≤
        peakGrowth D.mobility D.gradientCoefficient
          (secondDerivative D.freeEnergyDensity D.baseComposition)) ∧
      (∀ k, 0 < k →
        growthRate D.mobility D.gradientCoefficient
          (secondDerivative D.freeEnergyDensity D.baseComposition) k =
        peakGrowth D.mobility D.gradientCoefficient
          (secondDerivative D.freeEnergyDensity D.baseComposition) →
        k = fastestWavenumber D.gradientCoefficient
          (secondDerivative D.freeEnergyDensity D.baseComposition)) :=
  spinodalDispersion_main D.mobility D.gradientCoefficient
    (secondDerivative D.freeEnergyDensity D.baseComposition)
    D.mobility_pos D.gradientCoefficient_pos D.curvature_neg

end CHSPIN
