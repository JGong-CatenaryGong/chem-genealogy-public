import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GCEL

open ChemLean.Kernel
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-- Three-dimensional real Euclidean space, used for segment vectors and the end-to-end vector. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Ideal (freely jointed) chain model on a probability space of chain configurations.

    The fields record exactly the data stated in the theory card: `N` segments of length scale
    `b > 0`, an isotropic segment distribution with vanishing segment means, and the segment
    covariance `⟨b_j · b_k⟩ = b² δ_jk`.  Independence of the segments is not assumed separately:
    the card notes that the exact second moment only requires vanishing cross-covariance. -/
structure IdealChain (Config : Type*) [MeasurableSpace Config] where
  /-- Number of segments `N`. -/
  N : ℕ
  /-- Segment length scale `b`. -/
  b : ℝ
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- Probability measure on the configuration space. -/
  measure : Measure Config
  /-- The configuration measure is a probability measure. -/
  isProbability : IsProbabilityMeasure measure
  /-- Segment vectors `b_j(c)` in three dimensions. -/
  seg : Fin N → Config → Vec3
  /-- Each segment vector is integrable (finite first moment). -/
  seg_integrable : ∀ j, Integrable (seg j) measure
  /-- Isotropic segments: `⟨b_j⟩ = 0`. -/
  seg_mean_zero : ∀ j, ∫ c, seg j c ∂measure = 0
  /-- The segment inner products are integrable (finite second moments). -/
  seg_inner_integrable : ∀ j k, Integrable (fun c => ⟪seg j c, seg k c⟫) measure
  /-- Uncorrelated segments: `⟨b_j · b_k⟩ = b² δ_jk`. -/
  seg_inner : ∀ j k, ∫ c, ⟪seg j c, seg k c⟫ ∂measure = if j = k then b ^ 2 else 0

namespace IdealChain

/-- End-to-end vector `R_N = ∑_{j=1}^N b_j`. -/
noncomputable def endToEnd {Config : Type*} [MeasurableSpace Config]
    (C : IdealChain Config) (c : Config) : Vec3 :=
  ∑ j : Fin C.N, C.seg j c

end IdealChain

/-- Parameters of the long-chain Gaussian regime of an ideal chain.

    `N` is the (real-valued) segment count entering the continuum Gaussian density, `b` the
    segment length scale, `T` the absolute temperature, and `constants` the kernel interface
    supplying the Boltzmann constant `kB`. -/
structure GaussianRegime where
  /-- Physical constants interface; `constants.kB` is the Boltzmann constant. -/
  constants : PhysicalConstants
  /-- Segment number `N` entering the Gaussian density. -/
  N : ℝ
  /-- `N > 0`. -/
  N_pos : 0 < N
  /-- Segment length scale `b`. -/
  b : ℝ
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- Absolute temperature `T`. -/
  T : ℝ
  /-- `T > 0`. -/
  T_pos : 0 < T

namespace GaussianRegime

/-- Gaussian prefactor `[3 / (2π N b²)]^{3/2}` of the long-chain end-to-end density. -/
noncomputable def gaussianPrefactor (G : GaussianRegime) : ℝ :=
  (3 / (2 * Real.pi * G.N * G.b ^ 2)) ^ (3 / 2 : ℝ)

/-- Long-chain Gaussian end-to-end density
    `P_N(r) = [3 / (2π N b²)]^{3/2} exp[-3 r² / (2 N b²)]`. -/
noncomputable def gaussianDensity (G : GaussianRegime) (r : Vec3) : ℝ :=
  G.gaussianPrefactor * Real.exp (-(3 * ‖r‖ ^ 2 / (2 * G.N * G.b ^ 2)))

/-- Extension free energy `F(N, r) = F₀(N) + 3 k_B T r² / (2 N b²)` of the Gaussian regime. -/
noncomputable def extensionFreeEnergy (G : GaussianRegime) (F0 : ℝ) (r : Vec3) : ℝ :=
  F0 + 3 * G.constants.kB * G.T * ‖r‖ ^ 2 / (2 * G.N * G.b ^ 2)

/-- Entropic spring constant `k = 3 k_B T / (N b²)`. -/
noncomputable def entropicSpringConstant (G : GaussianRegime) : ℝ :=
  3 * G.constants.kB * G.T / (G.N * G.b ^ 2)

/-- Hookean restoring force `-3 k_B T r / (N b²)`. -/
noncomputable def restoringForce (G : GaussianRegime) (r : Vec3) : Vec3 :=
  -(G.entropicSpringConstant • r)

/-- Entropy change of the Gaussian chain between the undeformed state and extension `r`,
    obtained from the end-to-end density by `S(r) - S(0) = k_B ln (P_N(r) / P_N(0))`. -/
noncomputable def gaussianEntropyChange (G : GaussianRegime) (r : Vec3) : ℝ :=
  G.constants.kB * Real.log (G.gaussianDensity r / G.gaussianDensity 0)

end GaussianRegime

end GCEL
