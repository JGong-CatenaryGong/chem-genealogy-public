import Proofs.Algebra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Spinodal instability and fastest-growing mode

The proofs use only ordered-field algebra, the elementary sign of a product,
and the defining properties of `Real.sqrt` on a nonnegative radicand.

证明仅使用有序域代数、乘积符号规则以及 `Real.sqrt` 在非负被开方数上的定义性质。
-/

noncomputable section

namespace CHSPIN

/-- Negative curvature and positive gradient coefficient make both band
endpoints positive in squared-wavenumber coordinates. -/
theorem criticalSquared_pos {κ a : ℝ} (hκ : 0 < κ) (ha : a < 0) :
    0 < criticalSquared κ a := by
  exact div_pos (neg_pos.mpr ha) hκ

/-- The candidate fastest squared wavenumber is strictly positive. -/
theorem fastestSquared_pos {κ a : ℝ} (hκ : 0 < κ) (ha : a < 0) :
    0 < fastestSquared κ a := by
  exact div_pos (neg_pos.mpr ha) (mul_pos (by norm_num) hκ)

/-- The selected wavenumber is strictly positive. -/
theorem fastestWavenumber_pos {κ a : ℝ} (hκ : 0 < κ) (ha : a < 0) :
    0 < fastestWavenumber κ a := by
  exact Real.sqrt_pos.mpr (fastestSquared_pos hκ ha)

/-- Squaring the selected positive wavenumber recovers $-a/(2\kappa)$. -/
theorem fastestWavenumber_sq {κ a : ℝ} (hκ : 0 < κ) (ha : a < 0) :
    (fastestWavenumber κ a) ^ 2 = -a / (2 * κ) := by
  exact Real.sq_sqrt (fastestSquared_pos hκ ha).le

/-- Exact instability criterion from the Theory Card:
$\sigma(k)>0\iff 0<k^2<-a/\kappa$. -/
theorem instability_band (M κ a : ℝ) (hM : 0 < M) (hκ : 0 < κ) (ha : a < 0)
    (k : ℝ) :
    0 < growthRate M κ a k ↔ 0 < k ^ 2 ∧ k ^ 2 < -a / κ := by
  rw [growthRate_band_factor M κ a k hκ.ne']
  exact quartic_pos_iff (mul_pos hM hκ) (div_pos (neg_pos.mpr ha) hκ)

/-- The candidate mode attains the stated peak growth rate. -/
theorem growthRate_at_fastest (M κ a : ℝ) (_hM : 0 < M) (hκ : 0 < κ) (ha : a < 0) :
    growthRate M κ a (fastestWavenumber κ a) = peakGrowth M κ a := by
  rw [growthRate_complete_square M κ a _ hκ.ne', fastestWavenumber_sq hκ ha]
  simp [fastestSquared]

/-- The peak growth rate is strictly positive in the spinodal regime. -/
theorem peakGrowth_pos (M κ a : ℝ) (hM : 0 < M) (hκ : 0 < κ) (ha : a < 0) :
    0 < peakGrowth M κ a := by
  have ha2 : 0 < a ^ 2 := by
    nlinarith [mul_pos_of_neg_of_neg ha ha]
  exact div_pos (mul_pos hM ha2) (by linarith)

/-- No real wavenumber grows faster than the stated peak. -/
theorem growthRate_le_peak (M κ a : ℝ) (hM : 0 < M) (hκ : 0 < κ) (_ha : a < 0)
    (k : ℝ) : growthRate M κ a k ≤ peakGrowth M κ a := by
  rw [growthRate_complete_square M κ a k hκ.ne']
  have hterm : 0 ≤ M * κ * (k ^ 2 - fastestSquared κ a) ^ 2 :=
    mul_nonneg (mul_nonneg hM.le hκ.le) (sq_nonneg _)
  linarith

/-- Among positive wavenumbers, only `fastestWavenumber` attains the peak. -/
theorem eq_fastestWavenumber_of_growthRate_eq_peak
    (M κ a : ℝ) (hM : 0 < M) (hκ : 0 < κ) (ha : a < 0)
    {k : ℝ} (hk : 0 < k)
    (hkpeak : growthRate M κ a k = peakGrowth M κ a) :
    k = fastestWavenumber κ a := by
  have hcompleted := growthRate_complete_square M κ a k hκ.ne'
  have hprod : M * κ * (k ^ 2 - fastestSquared κ a) ^ 2 = 0 := by
    linarith
  have hsq : (k ^ 2 - fastestSquared κ a) ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (mul_pos hM hκ).ne'
  have hdelta : k ^ 2 - fastestSquared κ a = 0 := sq_eq_zero_iff.mp hsq
  have hk2 : k ^ 2 = fastestSquared κ a := sub_eq_zero.mp hdelta
  have hstar2 : (fastestWavenumber κ a) ^ 2 = fastestSquared κ a :=
    Real.sq_sqrt (fastestSquared_pos hκ ha).le
  have hsquares : k ^ 2 = (fastestWavenumber κ a) ^ 2 := hk2.trans hstar2.symm
  have hfactor :
      (k - fastestWavenumber κ a) * (k + fastestWavenumber κ a) = 0 := by
    calc
      (k - fastestWavenumber κ a) * (k + fastestWavenumber κ a) =
          k ^ 2 - (fastestWavenumber κ a) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsquares
  rcases mul_eq_zero.mp hfactor with hdiff | hsum
  · linarith
  · have hpos : 0 < k + fastestWavenumber κ a :=
      add_pos hk (fastestWavenumber_pos hκ ha)
    linarith

/-- Fully unpacked scalar form of the card's dispersion conclusions. -/
theorem dispersion_main_aux (M κ a : ℝ) (hM : 0 < M) (hκ : 0 < κ) (ha : a < 0) :
    (∀ k, 0 < growthRate M κ a k ↔ 0 < k ^ 2 ∧ k ^ 2 < -a / κ) ∧
      0 < fastestWavenumber κ a ∧
      (fastestWavenumber κ a) ^ 2 = -a / (2 * κ) ∧
      growthRate M κ a (fastestWavenumber κ a) = peakGrowth M κ a ∧
      0 < peakGrowth M κ a ∧
      (∀ k, growthRate M κ a k ≤ peakGrowth M κ a) ∧
      (∀ k, 0 < k → growthRate M κ a k = peakGrowth M κ a →
        k = fastestWavenumber κ a) := by
  refine ⟨instability_band M κ a hM hκ ha,
    fastestWavenumber_pos hκ ha, fastestWavenumber_sq hκ ha,
    growthRate_at_fastest M κ a hM hκ ha, peakGrowth_pos M κ a hM hκ ha,
    growthRate_le_peak M κ a hM hκ ha, ?_⟩
  intro k hk hkpeak
  exact eq_fastestWavenumber_of_growthRate_eq_peak M κ a hM hκ ha hk hkpeak

end CHSPIN
