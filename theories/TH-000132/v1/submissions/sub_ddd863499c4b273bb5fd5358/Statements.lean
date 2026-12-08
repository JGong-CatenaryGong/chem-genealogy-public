import Definitions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace GCEL

open MeasureTheory
open scoped BigOperators RealInnerProductSpace Gradient

/-! ## Part I: exact mean and second moment of the end-to-end vector -/

/-- Exact mean of the end-to-end vector: `⟨R_N⟩ = 0`.

    Uses only linearity of the expectation and the vanishing segment means. -/
theorem mean_endToEnd_eq_zero {Config : Type*} [MeasurableSpace Config]
    (C : IdealChain Config) :
    ∫ c, C.endToEnd c ∂C.measure = 0 := by
  unfold IdealChain.endToEnd
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ => C.seg_integrable j)]
  simp [C.seg_mean_zero]

/-- Exact second moment of the end-to-end vector for uncorrelated segments:
    `⟨R_N²⟩ = N b²`.

    Only the vanishing cross-covariance `⟨b_j · b_k⟩ = b² δ_jk` and integrability of the segment
    inner products are used; no independence assumption and no mean-zero assumption enter. -/
theorem mean_sq_sum_eq_of_uncorrelated
    {Config : Type*} [MeasurableSpace Config]
    (μ : Measure Config) (N : ℕ) (b : ℝ)
    (seg : Fin N → Config → Vec3)
    (hint : ∀ j k, Integrable (fun c => ⟪seg j c, seg k c⟫) μ)
    (hcov : ∀ j k, ∫ c, ⟪seg j c, seg k c⟫ ∂μ = if j = k then b ^ 2 else 0) :
    ∫ c, ‖∑ j : Fin N, seg j c‖ ^ 2 ∂μ = (N : ℝ) * b ^ 2 := by
  have hnorm : ∀ c, ‖∑ j : Fin N, seg j c‖ ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, ⟪seg j c, seg k c⟫ := by
    intro c
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum]
    rw [Finset.sum_comm]
  simp_rw [hnorm]
  rw [MeasureTheory.integral_finsetSum Finset.univ
        (fun j _ => integrable_finsetSum Finset.univ (fun k _ => hint j k))]
  have hinner : ∀ j, (∫ c, (∑ k : Fin N, ⟪seg j c, seg k c⟫) ∂μ) =
      ∑ k : Fin N, ∫ c, ⟪seg j c, seg k c⟫ ∂μ :=
    fun j => MeasureTheory.integral_finsetSum Finset.univ (fun k _ => hint j k)
  simp_rw [hinner, hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact second moment of the ideal chain: `⟨R_N²⟩ = N b²`. -/
theorem mean_sq_endToEnd {Config : Type*} [MeasurableSpace Config]
    (C : IdealChain Config) :
    ∫ c, ‖C.endToEnd c‖ ^ 2 ∂C.measure = (C.N : ℝ) * C.b ^ 2 :=
  mean_sq_sum_eq_of_uncorrelated C.measure C.N C.b C.seg C.seg_inner_integrable C.seg_inner

/-! ## Part II: the long-chain Gaussian density -/

/-- The Gaussian prefactor `[3 / (2π N b²)]^{3/2}` is strictly positive. -/
theorem gaussianPrefactor_pos (G : GaussianRegime) : 0 < G.gaussianPrefactor := by
  unfold GaussianRegime.gaussianPrefactor
  apply Real.rpow_pos_of_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN : 0 < G.N := G.N_pos
  have hb : 0 < G.b := G.b_pos
  positivity

/-- The long-chain Gaussian end-to-end density is strictly positive everywhere. -/
theorem gaussianDensity_pos (G : GaussianRegime) (r : Vec3) : 0 < G.gaussianDensity r :=
  mul_pos (gaussianPrefactor_pos G) (Real.exp_pos _)

/-- Logarithm of the Gaussian density:
    `ln P_N(r) = ln [3/(2πNb²)]^{3/2} - 3 r² / (2 N b²)`. -/
theorem log_gaussianDensity (G : GaussianRegime) (r : Vec3) :
    Real.log (G.gaussianDensity r) =
      Real.log G.gaussianPrefactor - 3 * ‖r‖ ^ 2 / (2 * G.N * G.b ^ 2) := by
  unfold GaussianRegime.gaussianDensity
  rw [Real.log_mul (ne_of_gt (gaussianPrefactor_pos G)) (ne_of_gt (Real.exp_pos _))]
  rw [Real.log_exp]
  ring

/-- Logarithm of the density ratio relative to the undeformed state:
    `ln (P_N(r) / P_N(0)) = -3 r² / (2 N b²)`. -/
theorem log_gaussianDensity_ratio (G : GaussianRegime) (r : Vec3) :
    Real.log (G.gaussianDensity r / G.gaussianDensity 0) =
      -(3 * ‖r‖ ^ 2) / (2 * G.N * G.b ^ 2) := by
  rw [Real.log_div (ne_of_gt (gaussianDensity_pos G r)) (ne_of_gt (gaussianDensity_pos G 0))]
  rw [log_gaussianDensity, log_gaussianDensity, norm_zero]
  ring

/-! ## Part III: entropic extension free energy and Hookean restoring force -/

/-- The card's quadratic extension free energy is exactly the Boltzmann inversion of the
    Gaussian density: with `F₀(N) = -k_B T ln [3/(2πNb²)]^{3/2}`,
    `-k_B T ln P_N(r) = F₀(N) + 3 k_B T r² / (2 N b²)`. -/
theorem boltzmannFreeEnergy_eq_extensionFreeEnergy (G : GaussianRegime)
    (F0 : ℝ) (hF0 : F0 = -G.constants.kB * G.T * Real.log G.gaussianPrefactor)
    (r : Vec3) :
    -G.constants.kB * G.T * Real.log (G.gaussianDensity r) = G.extensionFreeEnergy F0 r := by
  rw [log_gaussianDensity]
  unfold GaussianRegime.extensionFreeEnergy
  rw [hF0]
  ring

/-- Entropy change of the Gaussian chain:
    `S(r) - S(0) = k_B ln (P_N(r)/P_N(0)) = -3 k_B r² / (2 N b²)`. -/
theorem gaussianEntropyChange_eq (G : GaussianRegime) (r : Vec3) :
    G.gaussianEntropyChange r = -(3 * G.constants.kB * ‖r‖ ^ 2) / (2 * G.N * G.b ^ 2) := by
  unfold GaussianRegime.gaussianEntropyChange
  rw [log_gaussianDensity_ratio]
  ring

/-- The extension free energy change is purely entropic: with an extension-independent internal
    energy, `F(r) - F(0) = -T (S(r) - S(0))`.

    This is the formal content of the card's statement that the elastic stiffness comes from
    entropy rather than from energetic bond stretching. -/
theorem freeEnergyChange_eq_neg_T_entropyChange (G : GaussianRegime) (F0 : ℝ) (r : Vec3) :
    G.extensionFreeEnergy F0 r - G.extensionFreeEnergy F0 0 =
      -G.T * G.gaussianEntropyChange r := by
  rw [gaussianEntropyChange_eq]
  unfold GaussianRegime.extensionFreeEnergy
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- The extension free energy admits the form `F₀ + (3 k_B T / (2 N b²)) ‖r‖²`. -/
theorem extensionFreeEnergy_eq (G : GaussianRegime) (F0 : ℝ) (r : Vec3) :
    G.extensionFreeEnergy F0 r =
      F0 + (3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2)) * ‖r‖ ^ 2 := by
  unfold GaussianRegime.extensionFreeEnergy
  ring

/-- The entropic spring constant `3 k_B T / (N b²)` is strictly positive. -/
theorem entropicSpringConstant_pos (G : GaussianRegime) : 0 < G.entropicSpringConstant := by
  unfold GaussianRegime.entropicSpringConstant
  have hkB : 0 < G.constants.kB := G.constants.kB_pos
  have hT : 0 < G.T := G.T_pos
  have hN : 0 < G.N := G.N_pos
  have hb : 0 < G.b := G.b_pos
  positivity

/-- Fréchet derivative of the extension free energy at extension `r`. -/
theorem hasFDerivAt_extensionFreeEnergy (G : GaussianRegime) (F0 : ℝ) (r : Vec3) :
    HasFDerivAt (G.extensionFreeEnergy F0) (G.entropicSpringConstant • innerSL ℝ r) r := by
  have hfun : G.extensionFreeEnergy F0 =
      fun x : Vec3 => F0 + (3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2)) * ‖x‖ ^ 2 :=
    funext (extensionFreeEnergy_eq G F0)
  have h1 : HasFDerivAt (fun x : Vec3 => ‖x‖ ^ 2) (2 • innerSL ℝ r) r :=
    (hasStrictFDerivAt_norm_sq r).hasFDerivAt
  have h2 : HasFDerivAt
      (fun x : Vec3 => F0 + (3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2)) * ‖x‖ ^ 2)
      ((3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2)) • (2 • innerSL ℝ r)) r :=
    (h1.const_mul (3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2))).const_add F0
  have hk : G.entropicSpringConstant • innerSL ℝ r =
      (3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2)) • (2 • innerSL ℝ r) := by
    have hk' : G.entropicSpringConstant =
        2 * (3 * G.constants.kB * G.T / (2 * G.N * G.b ^ 2)) := by
      unfold GaussianRegime.entropicSpringConstant
      have hN : G.N ≠ 0 := ne_of_gt G.N_pos
      have hb : G.b ≠ 0 := ne_of_gt G.b_pos
      field_simp
    rw [hk']
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hfun, hk]
  exact h2

/-- Gradient of the extension free energy: `∇_r F = 3 k_B T r / (N b²)`. -/
theorem gradient_extensionFreeEnergy (G : GaussianRegime) (F0 : ℝ) (r : Vec3) :
    ∇ (G.extensionFreeEnergy F0) r = G.entropicSpringConstant • r := by
  have hgrad : HasGradientAt (G.extensionFreeEnergy F0) (G.entropicSpringConstant • r) r := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ Vec3 (G.entropicSpringConstant • r) =
        G.entropicSpringConstant • innerSL ℝ r := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    rw [hdual]
    exact hasFDerivAt_extensionFreeEnergy G F0 r
  exact hgrad.gradient

/-- The restoring force is minus the gradient of the extension free energy:
    `-∇_r F = -3 k_B T r / (N b²)`. -/
theorem restoringForce_eq_neg_gradient (G : GaussianRegime) (F0 : ℝ) (r : Vec3) :
    G.restoringForce r = -∇ (G.extensionFreeEnergy F0) r := by
  rw [gradient_extensionFreeEnergy]
  rfl

/-- Hookean form of the restoring force: the force is linear in `r` with stiffness
    `-k`, i.e. `⟨f(r), v⟩ = -k ⟨r, v⟩` for every displacement direction `v`. -/
theorem restoringForce_inner_eq (G : GaussianRegime) (r v : Vec3) :
    ⟪G.restoringForce r, v⟫ = -G.entropicSpringConstant * ⟪r, v⟫ := by
  unfold GaussianRegime.restoringForce
  simp only [inner_neg_left, real_inner_smul_left]
  ring

/-- Virtual-work characterization of the restoring force: along any displacement direction `v`,
    the extension free energy changes at rate `-⟨f(r), v⟩` at extension `r`. -/
theorem hasDerivAt_extensionFreeEnergy_along (G : GaussianRegime) (F0 : ℝ) (r v : Vec3) :
    HasDerivAt (fun t : ℝ => G.extensionFreeEnergy F0 (r + t • v))
      (-⟪G.restoringForce r, v⟫) 0 := by
  have hsm : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hpath : HasDerivAt (fun t : ℝ => r + t • v) v 0 := hsm.const_add r
  have hfd : HasFDerivAt (G.extensionFreeEnergy F0) (G.entropicSpringConstant • innerSL ℝ r)
      (r + (0 : ℝ) • v) := by
    simpa using hasFDerivAt_extensionFreeEnergy G F0 r
  have hcomp : HasDerivAt (fun t : ℝ => G.extensionFreeEnergy F0 (r + t • v))
      ((G.entropicSpringConstant • innerSL ℝ r) v) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := G.extensionFreeEnergy F0)
      (l' := G.entropicSpringConstant • innerSL ℝ r) hfd hpath
  have hval : (G.entropicSpringConstant • innerSL ℝ r) v = -⟪G.restoringForce r, v⟫ := by
    rw [restoringForce_inner_eq]
    change G.entropicSpringConstant * ⟪r, v⟫ = -(-G.entropicSpringConstant * ⟪r, v⟫)
    ring
  rwa [hval] at hcomp

/-! ## Part IV: relation between the exact second moment and the entropic spring constant -/

/-- The entropic spring constant is `3 k_B T / ⟨R_N²⟩`, with `⟨R_N²⟩ = N b²` given by the exact
    second-moment identity. -/
theorem springConstant_eq_three_kBT_div_meanSq
    {Config : Type*} [MeasurableSpace Config] (C : IdealChain Config) (kB T : ℝ) :
    3 * kB * T / (∫ c, ‖C.endToEnd c‖ ^ 2 ∂C.measure) =
      3 * kB * T / ((C.N : ℝ) * C.b ^ 2) := by
  rw [mean_sq_endToEnd]

/-- The extension free energy written with the exact mean-square end-to-end distance
    `⟨R_N²⟩ = N b²` in place of `N b²`. -/
theorem extensionFreeEnergy_eq_meanSq_form
    {Config : Type*} [MeasurableSpace Config] (C : IdealChain Config)
    (kB T F0 : ℝ) (r : Vec3) :
    F0 + 3 * kB * T * ‖r‖ ^ 2 / (2 * (∫ c, ‖C.endToEnd c‖ ^ 2 ∂C.measure)) =
      F0 + 3 * kB * T * ‖r‖ ^ 2 / (2 * (C.N : ℝ) * C.b ^ 2) := by
  rw [mean_sq_endToEnd]
  ring

/-- Linking the two halves of the theory: when the Gaussian-regime parameters `N` and `b`
    coincide with the segment count and segment length of an ideal chain, the entropic spring
    constant equals `3 k_B T` divided by the exact mean-square end-to-end distance
    `⟨R_N²⟩ = N b²`. -/
theorem entropicSpringConstant_eq_of_chain
    {Config : Type*} [MeasurableSpace Config] (C : IdealChain Config)
    (G : GaussianRegime) (hN : G.N = (C.N : ℝ)) (hb : G.b = C.b) :
    G.entropicSpringConstant =
      3 * G.constants.kB * G.T / (∫ c, ‖C.endToEnd c‖ ^ 2 ∂C.measure) := by
  rw [mean_sq_endToEnd]
  unfold GaussianRegime.entropicSpringConstant
  rw [hN, hb]

end GCEL
