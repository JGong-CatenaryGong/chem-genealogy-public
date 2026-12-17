import Definitions
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 桥引理：单指数积分、分支光子计数与可区分性 / Bridge lemmas

【中文】本模块证明：

1. 左端单体轨迹在符号映射 `kr = kfM`、`knr = kM` 下逐点等于右端瞬时态轨迹；
2. 左端非简并激基缔合物轨迹是两个右端单位初值单指数轨迹的缩放差；
3. 对任意非负辐射损失 `kDr`，左端延迟激基缔合物的全时积分光子数严格等于
   `(kDr / kD) * N0 * kfM / Γ`；简并分支由 Gamma 积分处理，非简并分支直接调用右端
   `PHOTONQY.photonCount_eq`；
4. 因此若显式桥 `kDr = kD` 失效，结果按 `kDr/kD` 改变，形成可检验的区分。

[English] This module proves the pointwise monomer/prompt-state symbol map, the scaled difference
representation of the nondegenerate excimer trajectory, and the exact complete-time photon count
`(kDr / kD) * N0 * kfM / Γ` for every nonnegative radiative loss `kDr`. The nondegenerate branch uses
the right endpoint's `PHOTONQY.photonCount_eq`; the degenerate branch uses the Gamma integral. The
factor `kDr/kD` also makes failure of the all-radiative bridge quantitatively distinguishable.
-/

noncomputable section

open MeasureTheory

namespace ChemRelation

/-- The left monomer trajectory is the right prompt-state trajectory under
    `kr = kfM` and `knr = kM`. -/
theorem monomerPopulation_eq_prompt (N0 kM kfM : ℝ) (t : ℝ) :
    EXCIMERKIN.monomerPopulation N0 kM kfM t =
      PHOTONQY.population N0 kfM kM t := by
  have harg : -(EXCIMERKIN.gamma kM kfM * t) =
      (-(PHOTONQY.totalRate kfM kM)) * t := by
    unfold EXCIMERKIN.gamma PHOTONQY.totalRate
    ring
  simp only [EXCIMERKIN.monomerPopulation, PHOTONQY.population, harg]

/-- The nondegenerate delayed excimer trajectory is a scaled difference of two unit-initial-value
    right prompt-state trajectories. This is a trajectory identity, not a model equivalence. -/
theorem excimerPopulationNondeg_eq_prompt_difference
    (N0 kM kfM kD : ℝ) (t : ℝ) :
    EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t =
      (N0 * kfM / (EXCIMERKIN.gamma kM kfM - kD)) *
        (PHOTONQY.population 1 kD 0 t -
          PHOTONQY.population 1 (EXCIMERKIN.gamma kM kfM) 0 t) := by
  have hD : PHOTONQY.population 1 kD 0 t = Real.exp (-(kD * t)) := by
    simp [PHOTONQY.population, PHOTONQY.totalRate, neg_mul]
  have hG : PHOTONQY.population 1 (EXCIMERKIN.gamma kM kfM) 0 t =
      Real.exp (-(EXCIMERKIN.gamma kM kfM * t)) := by
    simp [PHOTONQY.population, PHOTONQY.totalRate, neg_mul]
  rw [hD, hG]
  unfold EXCIMERKIN.excimerPopulationNondeg
  ring

/-- A positive-rate unit photon count is one; this is a direct corollary of the right endpoint. -/
lemma integral_rate_exp_eq_one {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-(a * t))) = 1 := by
  have h := PHOTONQY.photonCount_eq (N0 := 1) (kr := a) (knr := 0) ha (le_refl 0)
  simpa [PHOTONQY.photonCount, PHOTONQY.population, PHOTONQY.totalRate,
    neg_mul, ne_of_gt ha] using h

/-- Integrability of a decaying exponential on the physical half-line. -/
lemma integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  simpa [neg_mul] using h

/-- Integrability of a rate-weighted decaying exponential on the physical half-line. -/
lemma integrableOn_rate_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => a * Real.exp (-(a * t))) (Set.Ioi (0 : ℝ)) := by
  exact MeasureTheory.Integrable.const_mul (integrableOn_exp_neg_mul ha) a

/-- Evaluation of `∫ t exp(-a t)` by the Gamma integral. -/
lemma integral_t_exp_neg_mul_eq {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(a * t))) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) (by norm_num) ha
  have hGamma : Real.Gamma (2 : ℝ) = 1 := by
    calc
      Real.Gamma (2 : ℝ) = 1 * Real.Gamma 1 := by
        simpa using Real.Gamma_add_one (s := (1 : ℝ)) (by norm_num)
      _ = 1 := by rw [Real.Gamma_one, one_mul]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hGamma, mul_one] at h
  calc
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(a * t))) = (1 / a) ^ 2 := h
    _ = 1 / a ^ 2 := by rw [Real.rpow_two, one_div_pow]

/-- Nondegenerate branch of the exact photon-count formula, valid for any `kDr ≥ 0`. -/
lemma excimerPhotonCount_nondegenerate_eq_fraction
    (N0 kM kfM kD kDr photonYield : ℝ)
    (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD) (_hkDr : 0 ≤ kDr)
    (hne : EXCIMERKIN.gamma kM kfM ≠ kD) :
    excimerPhotonCount N0 kM kfM kD kDr photonYield =
      photonYield * (kDr / kD) * (N0 * kfM / EXCIMERKIN.gamma kM kfM) := by
  have hΓ : 0 < EXCIMERKIN.gamma kM kfM := by
    unfold EXCIMERKIN.gamma
    linarith
  have hΓne : EXCIMERKIN.gamma kM kfM ≠ 0 := ne_of_gt hΓ
  have hkDne : kD ≠ 0 := ne_of_gt hkD
  have hΔ : EXCIMERKIN.gamma kM kfM - kD ≠ 0 := sub_ne_zero.mpr hne
  have hIntD : (∫ t in Set.Ioi (0 : ℝ), kD * Real.exp (-(kD * t))) = 1 :=
    integral_rate_exp_eq_one hkD
  have hIntG : (∫ t in Set.Ioi (0 : ℝ),
      EXCIMERKIN.gamma kM kfM * Real.exp (-(EXCIMERKIN.gamma kM kfM * t))) = 1 :=
    integral_rate_exp_eq_one hΓ
  have hIntDG : (∫ t in Set.Ioi (0 : ℝ),
      kD * Real.exp (-(EXCIMERKIN.gamma kM kfM * t))) =
      kD / EXCIMERKIN.gamma kM kfM := by
    calc
      (∫ t in Set.Ioi (0 : ℝ),
          kD * Real.exp (-(EXCIMERKIN.gamma kM kfM * t))) =
          ∫ t in Set.Ioi (0 : ℝ),
            (kD / EXCIMERKIN.gamma kM kfM) *
              (EXCIMERKIN.gamma kM kfM *
                Real.exp (-(EXCIMERKIN.gamma kM kfM * t))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _ht
        field_simp [hΓne] <;> ring
      _ = (kD / EXCIMERKIN.gamma kM kfM) *
          ∫ t in Set.Ioi (0 : ℝ),
            EXCIMERKIN.gamma kM kfM *
              Real.exp (-(EXCIMERKIN.gamma kM kfM * t)) := by
        rw [integral_const_mul]
      _ = kD / EXCIMERKIN.gamma kM kfM := by rw [hIntG, mul_one]
  have hID : IntegrableOn (fun t : ℝ => kD * Real.exp (-(kD * t)))
      (Set.Ioi (0 : ℝ)) := integrableOn_rate_exp hkD
  have hIDG : IntegrableOn
      (fun t : ℝ => kD * Real.exp (-(EXCIMERKIN.gamma kM kfM * t)))
      (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.Integrable.const_mul
      (integrableOn_exp_neg_mul hΓ) kD
  have hfun : (fun t : ℝ =>
      (photonYield * kDr) * EXCIMERKIN.excimerPopulationNondeg N0 kM kfM kD t) =
      (fun t : ℝ => (photonYield * kDr * N0 * kfM /
        (kD * (EXCIMERKIN.gamma kM kfM - kD))) *
        (kD * Real.exp (-(kD * t)) -
          kD * Real.exp (-(EXCIMERKIN.gamma kM kfM * t)))) := by
    funext t
    unfold EXCIMERKIN.excimerPopulationNondeg
    have hcomm : -(EXCIMERKIN.gamma kM kfM * t) = -(t * EXCIMERKIN.gamma kM kfM) := by
      ring
    rw [hcomm]
    field_simp [hkDne, hΔ] <;> ring
  simp only [excimerPhotonCount, excimerBranchPopulation, ite_eq_right hne]
  rw [hfun, integral_const_mul, integral_sub hID hIDG, hIntD, hIntDG]
  field_simp [hΔ, hΓne, hkDne] <;> ring

/-- Degenerate branch of the exact photon-count formula, valid for any `kDr ≥ 0`. -/
lemma excimerPhotonCount_degenerate_eq_fraction
    (N0 kM kfM kD kDr photonYield : ℝ)
    (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD) (_hkDr : 0 ≤ kDr)
    (hdeg : EXCIMERKIN.gamma kM kfM = kD) :
    excimerPhotonCount N0 kM kfM kD kDr photonYield =
      photonYield * (kDr / kD) * (N0 * kfM / EXCIMERKIN.gamma kM kfM) := by
  have hΓ : 0 < EXCIMERKIN.gamma kM kfM := by
    unfold EXCIMERKIN.gamma
    linarith
  have hΓne : EXCIMERKIN.gamma kM kfM ≠ 0 := ne_of_gt hΓ
  have hkDne : kD ≠ 0 := ne_of_gt hkD
  have hInt : (∫ t in Set.Ioi (0 : ℝ),
      t * Real.exp (-(EXCIMERKIN.gamma kM kfM * t))) =
      1 / EXCIMERKIN.gamma kM kfM ^ 2 := integral_t_exp_neg_mul_eq hΓ
  have hfun : (fun t : ℝ =>
      (photonYield * kDr) *
        EXCIMERKIN.excimerPopulationDeg N0 kfM (EXCIMERKIN.gamma kM kfM) t) =
      (fun t : ℝ => (photonYield * kDr * N0 * kfM) *
        (t * Real.exp (-(EXCIMERKIN.gamma kM kfM * t)))) := by
    funext t
    unfold EXCIMERKIN.excimerPopulationDeg
    ring
  simp only [excimerPhotonCount, excimerBranchPopulation, ite_eq_left hdeg]
  rw [hfun, integral_const_mul, hInt]
  rw [hdeg]
  field_simp [hkDne] <;> ring

/-- Unified exact photon-count formula for both left branches. -/
theorem excimerPhotonCount_eq_branching_fraction
    (N0 kM kfM kD kDr photonYield : ℝ)
    (hkM : 0 < kM) (hkf : 0 < kfM) (hkD : 0 < kD) (_hkDr : 0 ≤ kDr) :
    excimerPhotonCount N0 kM kfM kD kDr photonYield =
      photonYield * (kDr / kD) * (N0 * kfM / EXCIMERKIN.gamma kM kfM) := by
  by_cases hdeg : EXCIMERKIN.gamma kM kfM = kD
  · exact excimerPhotonCount_degenerate_eq_fraction
      N0 kM kfM kD kDr photonYield hkM hkf hkD _hkDr hdeg
  · exact excimerPhotonCount_nondegenerate_eq_fraction
      N0 kM kfM kD kDr photonYield hkM hkf hkD _hkDr hdeg

end ChemRelation

end
