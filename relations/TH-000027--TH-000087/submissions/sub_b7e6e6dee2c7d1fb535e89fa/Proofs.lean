/-
  Relation package: TH-000027 × TH-000087

  Proofs.lean — 关系分析的证明层 / proof layer of the relation analysis.

  【中文】本文件证明组合方案 `ChemRelation.ComposedScheme` 上的全部技术性结论：
  振动分辨磷光产率（`levelYield`）对振动量子数求和后精确回到左侧卡片的磷光产率
  $\Phi_P$；未求和的产率比精确等于左侧卡片的比值公式
  $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$；逐能级产率非负且不超过 $\Phi_P$；谱的一阶矩
  等于 $\Phi_P$ 乘以右侧的 Huang–Rhys 因子 $S$，从而归一化一阶矩恰为 $S$；
  在无位移（$S=0$）极限下退化为单能级方案，而在有位移时 $v=1$ 的产率严格为正，
  因此组合方案与单能级方案在“振动分辨”观测下可区分。另证明桥前提的排除点：
  若振动权重不归一（右侧求和定则失效），边缘化恒等式失败。

  [English] This file proves all technical results on the composed scheme
  `ChemRelation.ComposedScheme`: the vibrational-resolved phosphorescence yield
  (`levelYield`) sums exactly back to the left card's phosphorescence yield $\Phi_P$;
  the un-summed yield ratio equals exactly the left card's ratio formula
  $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$; every level yield is nonnegative and bounded by
  $\Phi_P$; the first moment of the spectrum is $\Phi_P$ times the right side's
  Huang–Rhys factor $S$, so the normalized first moment is exactly $S$; in the
  no-displacement ($S=0$) limit the scheme collapses to the single-level scheme,
  while for a displaced equilibrium the $v=1$ yield is strictly positive, so the
  composed scheme is distinguishable from the single-level scheme at vibrational
  resolution. It also proves the exclusion point of the bridge premises: if the
  vibrational weights are not normalized (the right sum rule fails), the
  marginalization identity fails.
-/
import Definitions

namespace ChemRelation

open scoped BigOperators

noncomputable section

namespace ComposedScheme

variable (C : ComposedScheme)

/-! ### Marginalization: the composed spectrum sums back to Φ_P -/

/-- **边缘化恒等式**：对任一层级无关分支函数 `b`，逐振动能级的磷光产率之和恰为
    左侧卡片的磷光产率 $\Phi_P$。
    **Marginalization identity.** For any level-independent branching function `b`,
    the sum of the vibrational-resolved phosphorescence yields is exactly the left
    card's phosphorescence yield $\Phi_P$. -/
theorem levelYield_tsum (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) :
    ∑' v : ℕ, C.levelYield b v = C.kinetics.phosphorescenceYield := by
  have hfun : (fun v : ℕ => C.levelYield b v)
      = fun v : ℕ => C.kinetics.phosphorescenceYield * C.vibrations.intensity v := by
    funext v
    exact C.levelYield_eq_phosphorescence_mul b hb v
  rw [hfun, tsum_mul_left, C.vibrations.tsum_sum, mul_one]

/-- **比例恒等式**：组合方案的（求和后）磷光/荧光比等于左侧卡片的主结论。
    **Ratio identity.** The (summed) phosphorescence-to-fluorescence ratio of the
    composed scheme equals the left card's main conclusion. -/
theorem levelYield_ratio_tsum (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) :
    (∑' v : ℕ, C.levelYield b v) / C.kinetics.fluorescenceYield
      = (C.kinetics.kISC / C.kinetics.kF) *
          (C.kinetics.kP / (C.kinetics.kP + C.kinetics.kNR)) := by
  rw [C.levelYield_tsum b hb]
  exact C.kinetics.phosphorescenceYield_div_fluorescenceYield

/-! ### Positivity and the probability bound -/

/-- 每个振动能级的磷光产率非负。
    Every vibrational level carries a nonnegative phosphorescence yield. -/
theorem levelYield_nonneg (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) (v : ℕ) :
    0 ≤ C.levelYield b v := by
  have hP : 0 ≤ C.kinetics.phosphorescenceYield := C.kinetics.phosphorescenceYield_nonneg
  have hi : 0 ≤ C.vibrations.intensity v :=
    FCPOIS.fcIntensity_nonneg C.vibrations.S C.vibrations.S_nonneg v
  rw [C.levelYield_eq_phosphorescence_mul b hb v]
  exact mul_nonneg hP hi

/-- 单个振动能级的磷光产率不超过（振动求和后的）总磷光产率。
    A single vibrational level never carries more than the summed yield $\Phi_P$. -/
theorem levelYield_le_phosphorescence (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) (v : ℕ) :
    C.levelYield b v ≤ C.kinetics.phosphorescenceYield := by
  have hP : 0 ≤ C.kinetics.phosphorescenceYield := C.kinetics.phosphorescenceYield_nonneg
  have hi : C.vibrations.intensity v ≤ 1 :=
    FCPOIS.fcIntensity_le_one C.vibrations.S C.vibrations.S_nonneg v
  rw [C.levelYield_eq_phosphorescence_mul b hb v]
  calc C.kinetics.phosphorescenceYield * C.vibrations.intensity v
      ≤ C.kinetics.phosphorescenceYield * 1 := mul_le_mul_of_nonneg_left hi hP
    _ = C.kinetics.phosphorescenceYield := mul_one _

/-! ### Moments of the resolved spectrum -/

/-- **一阶矩**：振动分辨磷光产率的一阶矩恰为 $\Phi_P\cdot S$，即左侧产率乘以右侧
    Huang–Rhys 因子；两侧因此通过一个可观测量相连。
    **First moment.** The first moment of the resolved phosphorescence yields is
    exactly $\Phi_P\cdot S$, the left yield times the right Huang–Rhys factor. -/
theorem levelYield_mean (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) :
    ∑' v : ℕ, (v : ℝ) * C.levelYield b v
      = C.kinetics.phosphorescenceYield * C.vibrations.S := by
  have hfun : (fun v : ℕ => (v : ℝ) * C.levelYield b v)
      = fun v : ℕ => C.kinetics.phosphorescenceYield *
          ((v : ℝ) * C.vibrations.intensity v) := by
    funext v
    rw [C.levelYield_eq_phosphorescence_mul b hb v]
    ring
  rw [hfun, tsum_mul_left, C.vibrations.tsum_mean]

/-- **方差恒等式**：二阶中心矩为 $\Phi_P\cdot S$，与右侧“方差等于均值”的 Poisson 特征一致。
    **Variance identity.** The second central moment is $\Phi_P\cdot S$, matching the
    right side's Poisson signature "variance equals mean". -/
theorem levelYield_variance (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) :
    ∑' v : ℕ, ((v : ℝ) - C.vibrations.S) ^ 2 * C.levelYield b v
      = C.kinetics.phosphorescenceYield * C.vibrations.S := by
  have hfun : (fun v : ℕ => ((v : ℝ) - C.vibrations.S) ^ 2 * C.levelYield b v)
      = fun v : ℕ => C.kinetics.phosphorescenceYield *
          (((v : ℝ) - C.vibrations.S) ^ 2 * C.vibrations.intensity v) := by
    funext v
    rw [C.levelYield_eq_phosphorescence_mul b hb v]
    ring
  rw [hfun, tsum_mul_left, C.vibrations.tsum_variance]

/-- **归一化一阶矩**：谱的平均振动量子数恰等于 Huang–Rhys 因子 $S$，与动力学速率常数无关。
    **Normalized first moment.** The mean vibrational quantum number of the
    phosphorescence band equals the Huang–Rhys factor $S$, independently of the
    kinetic rate constants. -/
theorem levelYield_meanRatio (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching)
    (hP : C.kinetics.phosphorescenceYield ≠ 0) :
    (∑' v : ℕ, (v : ℝ) * C.levelYield b v) / (∑' v : ℕ, C.levelYield b v)
      = C.vibrations.S := by
  rw [C.levelYield_tsum b hb, C.levelYield_mean b hb]
  exact mul_div_cancel_left₀ C.vibrations.S hP

/-! ### Regime limit and distinguishability -/

/-- **极限退化**：无位移（$\Delta q=0$，故 $S=0$）时振动分辨方案精确退化为单能级方案：
    全部磷光集中在 $v=0$（权重 1），$v\ge 1$ 的产率为零，谱的一阶矩为零。
    **Regime limit.** With no displacement ($\Delta q=0$, hence $S=0$) the resolved
    scheme collapses exactly to the single-level scheme: all phosphorescence sits at
    $v=0$ (weight one), every $v\ge 1$ yield vanishes, and the first moment is zero. -/
theorem levelYield_collapse (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching)
    (hΔ : C.vibrations.Δq = 0) :
    C.levelYield b 0 = C.kinetics.phosphorescenceYield ∧
      (∀ v : ℕ, C.levelYield b (v + 1) = 0) ∧
      (∑' v : ℕ, (v : ℝ) * C.levelYield b v = 0) := by
  have hS : C.vibrations.S = 0 := C.vibrations.S_eq_zero_of_no_displacement hΔ
  have hi0 : C.vibrations.intensity 0 = 1 := by
    simp [FCPOIS.DisplacedEqualFrequencyModel.intensity, FCPOIS.fcIntensity, hS]
  refine ⟨?_, ?_, ?_⟩
  · rw [C.levelYield_eq_phosphorescence_mul b hb 0, hi0, mul_one]
  · intro v
    have hisucc : C.vibrations.intensity (v + 1) = 0 := by
      simp [FCPOIS.DisplacedEqualFrequencyModel.intensity, FCPOIS.fcIntensity, hS]
    rw [C.levelYield_eq_phosphorescence_mul b hb (v + 1), hisucc, mul_zero]
  · rw [C.levelYield_mean b hb, hS, mul_zero]

/-- **可区分性**：有位移（$\Delta q\neq 0$，故 $S>0$）且 $\Phi_P>0$ 时，$v=1$ 能级上的
    磷光产率严格为正；单能级方案（$S=0$ 极限）在该能级上恒为零，故两个方案在振动
    分辨观测下可区分，而在边缘化（求和）后不可区分。
    **Distinguishability.** For a displaced equilibrium ($\Delta q\neq 0$, hence
    $S>0$) and $\Phi_P>0$, the $v=1$ yield is strictly positive; the single-level
    scheme ($S=0$ limit) assigns zero there.  The two schemes are therefore
    distinguishable at vibrational resolution and indistinguishable after
    marginalization. -/
theorem levelYield_one_pos_of_displaced (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching)
    (hΔ : C.vibrations.Δq ≠ 0) (hP : 0 < C.kinetics.phosphorescenceYield) :
    0 < C.levelYield b 1 := by
  have hSne : C.vibrations.S ≠ 0 := by
    intro h
    exact hΔ ((C.vibrations.S_eq_zero_iff).mp h)
  have hS : 0 < C.vibrations.S :=
    lt_of_le_of_ne (C.vibrations.S_nonneg) (Ne.symm hSne)
  have hi : 0 < C.vibrations.intensity 1 :=
    FCPOIS.fcIntensity_pos C.vibrations.S hS 1
  rw [C.levelYield_eq_phosphorescence_mul b hb 1]
  exact mul_pos hP hi

/-- **未归一化产率比**：逐能级产率比等于左侧比值公式乘以振动权重。
    **Resolved ratio.** The level-resolved yield ratio is the left ratio formula
    times the vibrational weight. -/
theorem levelRatio_eq (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) (v : ℕ) :
    C.levelRatio b v
      = ((C.kinetics.kISC / C.kinetics.kF) *
            (C.kinetics.kP / (C.kinetics.kP + C.kinetics.kNR))) *
          C.vibrations.intensity v := by
  unfold ComposedScheme.levelRatio
  rw [C.levelYield_eq_phosphorescence_mul b hb v]
  have hassoc :
      C.kinetics.phosphorescenceYield * C.vibrations.intensity v /
          C.kinetics.fluorescenceYield
        = (C.kinetics.phosphorescenceYield / C.kinetics.fluorescenceYield) *
            C.vibrations.intensity v := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hassoc, C.kinetics.phosphorescenceYield_div_fluorescenceYield]

end ComposedScheme

/-! ### Exclusion point: the bridge needs the right sum rule -/

/-- **排除点引理（桥前提必要性）**：若振动权重不归一（右侧求和定则失效），则即使
    层级无关分支前提成立，边缘化后也不再回到 $\Phi_P$。因此“求和定则”这一来自右侧
    可证结论的前提是桥的必要条件，而不是装饰。
    **Exclusion-point lemma (necessity of the right sum rule).** If the vibrational
    weights are not normalized (the right sum rule fails), then even with
    level-independent branching the marginal no longer returns $\Phi_P$.  The sum
    rule — a proved result on the right side — is therefore a necessary premise of
    the bridge, not decoration. -/
theorem marginal_ne_of_unnormalized (L : FluorPhos.LevelScheme) (w : ℕ → ℝ)
    (hw : (∑' v : ℕ, w v) ≠ 1) (hP : L.phosphorescenceYield ≠ 0) :
    (∑' v : ℕ, L.phosphorescenceYield * w v) ≠ L.phosphorescenceYield := by
  intro h
  rw [tsum_mul_left] at h
  have hz : L.phosphorescenceYield * ((∑' v : ℕ, w v) - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hz with h1 | h1
  · exact hP h1
  · exact hw (sub_eq_zero.mp h1)

/-! ### Shared normalized-branching structure -/

/-- **共享归一化结构**：两侧的归一化恒等式是同一“分支划分”模式的实例：S₁ 三个分支比
    之和为 1、T₁ 两个分支比之和为 1、右侧 Poisson 权重之和为 1。这解释了为何右侧的
    求和定则能闭合左侧的部分产率。
    **Shared normalized-branching structure.** The normalization identities of the two
    sides are instances of one "partition of a branch" pattern: the three S₁ branching
    fractions sum to one, the two T₁ branching fractions sum to one, and the right
    side's Poisson weights sum to one.  This is why the right sum rule closes the left
    partial yield. -/
theorem shared_partition_of_unity (L : FluorPhos.LevelScheme) (S : ℝ) :
    (L.fluorescenceYield + L.intersystemCrossingYield + L.internalConversionYield = 1) ∧
      (L.tripletPhosphorescenceBranching + L.tripletNonradiativeYield = 1) ∧
      (∑' v : ℕ, FCPOIS.fcIntensity S v = 1) :=
  ⟨L.singletBranching_sum, L.tripletBranching_sum, FCPOIS.fcIntensity_tsum_sum S⟩

end

end ChemRelation
