/-
  Proofs for the conditional composition of TH-000254 and TH-000240.
  Only the accepted endpoint declarations and elementary ordered-field algebra
  are used.

  TH-000254 与 TH-000240 条件组合的证明。仅使用双方已接受接口中的声明与
  有序域初等代数。
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace ChemRelation

/-- The right monomer rate is strictly positive under the bridge parameters.
/ 在桥参数下，右侧单体速率严格为正。 -/
theorem monomerRate_positive (kappa : ℝ) (mu : FRENKEL2.Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu) :
    0 < FRENKEL2.monomerRate kappa mu := by
  unfold FRENKEL2.monomerRate
  exact mul_pos hkappa hmu

/-- The canonical radiative-rate family satisfies the left strict-positivity
assumption. / 规范辐射速率族满足左侧严格正性假设。 -/
theorem parallelBrightKr_admissible (kappa : ℝ) (mu : FRENKEL2.Dipole)
    (h : 0 < kappa ∧ 0 < FRENKEL2.dipoleNormSq mu) :
    ∀ m s, 0 < parallelBrightKr kappa mu m s := by
  intro m s
  cases s with
  | ref =>
      simpa [parallelBrightKr] using
        monomerRate_positive kappa mu h.1 h.2
  | agg =>
      simpa [parallelBrightKr] using
        FRENKEL2.bright_channel_rate_positive kappa mu h.1 h.2

/-- A positive shared nonradiative rate satisfies the left nonnegativity
assumption. / 严格正的共享非辐射速率满足左侧非负性假设。 -/
theorem sharedKnr_admissible (n : ℝ) (hn : 0 ≤ n) :
    ∀ m s, 0 ≤ sharedKnr n m s := by
  intro m s
  exact hn

/-- Accepted right-hand parallel bright-rate doubling. / 右侧已接受的平行亮通道
速率加倍定理。 -/
theorem parallel_bright_rate_eq_two_monomer (kappa : ℝ) (mu : FRENKEL2.Dipole) :
    FRENKEL2.radiativeRate kappa (FRENKEL2.muPlus mu mu) =
      2 * FRENKEL2.monomerRate kappa mu :=
  (FRENKEL2.parallel_radiative_rates kappa mu).1

/-- Accepted right-hand parallel dark-rate vanishing. / 右侧已接受的平行暗通道
速率归零定理。 -/
theorem parallel_dark_rate_zero (kappa : ℝ) (mu : FRENKEL2.Dipole) :
    FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu) = 0 :=
  (FRENKEL2.parallel_radiative_rates kappa mu).2

/-- Under the symbol mapping, the left response is exactly the response for a
doubled aggregation radiative rate. / 在符号映射下，左侧响应恰为聚集辐射速率
加倍时的响应。 -/
theorem canonical_response_eq_doubled (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ) :
    AIEMORPH.responseAt (parallelBrightKr kappa mu) (sharedKnr n) () =
      AIEMORPH.delta (2 * FRENKEL2.monomerRate kappa mu) n
        (FRENKEL2.monomerRate kappa mu) n := by
  simp only [AIEMORPH.responseAt, parallelBrightKr, sharedKnr]
  rw [parallel_bright_rate_eq_two_monomer]

/-- The left main sign criterion, instantiated at the decoded Frenkel rates,
proves a strictly positive aggregation response. / 将左侧主符号判据实例化到解码后的
Frenkel 速率，可证聚集响应严格为正。 -/
theorem canonical_response_positive (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ)
    (h : bridgePremise kappa mu n) :
    0 < AIEMORPH.responseAt (parallelBrightKr kappa mu) (sharedKnr n) () := by
  have hkr := parallelBrightKr_admissible kappa mu ⟨h.1, h.2.1⟩
  have hknr := sharedKnr_admissible n (le_of_lt h.2.2)
  have hcriterion := AIEMORPH.response_sign_criterion
    (parallelBrightKr kappa mu) (sharedKnr n) hkr hknr ()
  apply hcriterion.1.mpr
  change FRENKEL2.monomerRate kappa mu * n <
    FRENKEL2.radiativeRate kappa (FRENKEL2.muPlus mu mu) * n
  rw [parallel_bright_rate_eq_two_monomer]
  have hm := monomerRate_positive kappa mu h.1 h.2.1
  have hmlt : FRENKEL2.monomerRate kappa mu < 2 * FRENKEL2.monomerRate kappa mu := by
    linarith
  exact mul_lt_mul_of_pos_right hmlt h.2.2

/-- The strict response sign transfers to the signed discriminant by the left
criterion. / 严格响应符号通过左侧判据迁移到有符号判别式。 -/
theorem canonical_discriminant_positive (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ)
    (h : bridgePremise kappa mu n) :
    0 < AIEMORPH.discriminantAt (parallelBrightKr kappa mu) (sharedKnr n) () := by
  have hkr := parallelBrightKr_admissible kappa mu ⟨h.1, h.2.1⟩
  have hknr := sharedKnr_admissible n (le_of_lt h.2.2)
  have hcriterion := AIEMORPH.discriminant_sign_criterion
    (parallelBrightKr kappa mu) (sharedKnr n) hkr hknr ()
  exact hcriterion.1.mp (canonical_response_positive kappa mu n h)

/-- The parallel dark rate cannot be strictly positive. / 平行暗通道速率不可能
严格为正。 -/
theorem parallel_dark_rate_not_positive (kappa : ℝ) (mu : FRENKEL2.Dipole) :
    ¬ 0 < FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu) := by
  rw [parallel_dark_rate_zero]
  exact lt_irrefl 0

/-- Core conditional-composition proof. / 核心条件组合证明。 -/
theorem result (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ)
    (h : bridgePremise kappa mu n) : ResultStatement kappa mu n := by
  exact ⟨canonical_response_eq_doubled kappa mu n,
    canonical_response_positive kappa mu n h,
    canonical_discriminant_positive kappa mu n h,
    parallel_dark_rate_zero kappa mu,
    parallel_dark_rate_not_positive kappa mu⟩

/-- Boundary: with zero shared nonradiative rate, both yields equal one and the
decoded response is exactly zero, so the strict-enhancement conclusion cannot
be extended to that boundary. / 边界：共享非辐射速率为零时两个产率均为一，
解码响应恰为零，因此严格增强结论不能延伸到该边界。 -/
theorem zero_shared_nonradiative (kappa : ℝ) (mu : FRENKEL2.Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu) :
    AIEMORPH.responseAt (parallelBrightKr kappa mu) (sharedKnr 0) () = 0 := by
  rw [canonical_response_eq_doubled]
  have hm := monomerRate_positive kappa mu hkappa hmu
  have h := AIEMORPH.response_sign_of_rates
    (2 * FRENKEL2.monomerRate kappa mu) 0 (FRENKEL2.monomerRate kappa mu) 0
    (mul_pos (by norm_num) hm) (le_refl 0) hm (le_refl 0)
  exact h.2.1.mpr (by simp)

/-- Boundary: mapping the parallel dark channel into any left rate family is
incompatible with the left family's universal strict radiative positivity.
/ 边界：把平行暗通道映射进任意左侧速率族，都与该速率族的全称严格辐射正性
不相容。 -/
theorem dark_mapping_incompatible {M : Type*} (kr : M → AIEMORPH.Env → ℝ)
    (m : M) (kappa : ℝ) (mu : FRENKEL2.Dipole)
    (hkr : ∀ m s, 0 < kr m s)
    (hmap : kr m AIEMORPH.Env.agg =
      FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu)) : False := by
  have hp := hkr m AIEMORPH.Env.agg
  rw [hmap, parallel_dark_rate_zero] at hp
  exact (lt_irrefl (0 : ℝ)) hp

end ChemRelation
